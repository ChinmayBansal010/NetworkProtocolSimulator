import tkinter as tk
from tkinter import ttk, filedialog
import random
import time
import math
import json
import collections
from datetime import datetime

C = {
    "bg0": "#0a0c0f", "bg1": "#10141a", "bg2": "#161c24", "bg3": "#1e2630",
    "border": "#2a3440", "border2": "#3a4a58",
    "accent": "#00d4ff", "green": "#00ff88", "orange": "#ff6b35",
    "purple": "#b44fff", "warn": "#ffb800", "danger": "#ff3b3b",
    "text0": "#e8edf2", "text1": "#8fa0b0", "text2": "#4a6070",
    "yellow": "#f1e05a",
}

PRESETS = {
    "Perfect Link":  dict(ber=0,   loss=0,  ack_loss=0,  latency=100,  jitter=0,   win_size=10),
    "Noisy WiFi":    dict(ber=3,   loss=5,  ack_loss=2,  latency=30,   jitter=20,  win_size=8),
    "Mobile 4G":     dict(ber=5,   loss=12, ack_loss=4,  latency=80,   jitter=60,  win_size=6),
    "Satellite":     dict(ber=1,   loss=2,  ack_loss=1,  latency=600,  jitter=100, win_size=20),
    "Lossy Link":    dict(ber=10,  loss=30, ack_loss=10, latency=500,  jitter=200, win_size=10),
    "Congested":     dict(ber=2,   loss=20, ack_loss=15, latency=2000, jitter=500, win_size=4),
}

SPEEDS = [0.25, 0.5, 1.0, 2.0, 4.0]

PROTOCOL_NAMES = ["Stop-and-Wait", "GBN", "SR", "TCP Reno"]

class MovingPacket:
    _id_counter = 0

    def __init__(self, canvas, x1, y1, x2, y2, seq, is_ack,
                 lost=False, corrupted=False, base_speed=1.0, on_arrive=None):
        MovingPacket._id_counter += 1
        self.pkt_id = MovingPacket._id_counter
        self.canvas = canvas
        self.seq = seq
        self.is_ack = is_ack
        self.lost = lost
        self.corrupted = corrupted
        self.on_arrive = on_arrive
        self.base_speed = base_speed
        self.progress = 0.0
        self.done = False
        self.exploded = False
        self.mangled_colored = False
        self.drop_x = random.uniform(0.35, 0.6)
        self.timestamp = time.time()

        self.sx, self.sy = x1, y1
        self.ex, self.ey = x2, y2
        self.cx = x1
        self.cy = y1

        color = C["purple"] if is_ack else C["accent"]
        if is_ack:
            self.shape = canvas.create_oval(x1-8, y1-8, x1+8, y1+8,
                                            fill=color, outline="white", width=1, tags="pkt")
        else:
            self.shape = canvas.create_rectangle(x1-12, y1-8, x1+12, y1+8,
                                                 fill=color, outline="white", width=1, tags="pkt")
        self.label = canvas.create_text(x1, y1, text=str(seq),
                                        fill="#0a0c0f", font=("Consolas", 8, "bold"), tags="pkt")

    def step(self, dt_speed):
        if self.done:
            return
        self.progress += dt_speed * self.base_speed
        if self.progress >= 1.0:
            self.progress = 1.0

        if self.lost and self.progress >= self.drop_x and not self.exploded:
            self.exploded = True
            self.canvas.itemconfig(self.shape, fill=C["danger"])
            self.canvas.after(200, self._remove)
            self.done = True
            return

        if self.corrupted and self.progress >= 0.3 and not self.mangled_colored:
            self.mangled_colored = True
            self.canvas.itemconfig(self.shape, fill=C["warn"])

        nx = self.sx + (self.ex - self.sx) * self.progress
        ny = self.sy + (self.ey - self.sy) * self.progress
        dx, dy = nx - self.cx, ny - self.cy
        self.canvas.move(self.shape, dx, dy)
        self.canvas.move(self.label, dx, dy)
        self.cx, self.cy = nx, ny

        if self.progress >= 1.0:
            self.done = True
            self._remove()
            if not self.lost and not self.corrupted and self.on_arrive:
                self.on_arrive()

    def _remove(self):
        try:
            self.canvas.delete(self.shape)
            self.canvas.delete(self.label)
        except Exception:
            pass

    def destroy(self):
        self._remove()
        self.done = True

class ProtocolEngine(ttk.Frame):
    def __init__(self, parent, protocol_name, shared_vars):
        super().__init__(parent, style="Dark.TFrame")
        self.proto = protocol_name
        self.svars = shared_vars

        self.running = False
        self.paused = False
        self.speed_idx = 2

        self.base_seq = 0
        self.next_seq = 0
        self.expected_seq = 0
        self.recv_base = 0
        self.cwnd = 1.0
        self.ssthresh = 32
        self.dup_acks = 0
        self.last_ack = -1
        self.tcp_state = "SLOW_START"
        self.timer_start = time.time()

        self.stats = dict(sent=0, recv=0, data_drop=0, ack_drop=0,
                          timeouts=0, corrupted=0, retrans=0)
        self.cwnd_history = collections.deque([0] * 120, maxlen=120)
        self.sr_acked = set()
        self.sr_buf = {}
        self.sr_timers = {}

        self.packets = []
        self.heatmap = [0] * 40
        self.start_time = time.time()

        self._engine_job = None
        self._anim_job = None

        self._build_ui()
        self._draw_static()
        self._anim_loop()

    def _build_ui(self):
        self.columnconfigure(0, weight=1)
        self.rowconfigure(1, weight=1)

        ribbon = tk.Frame(self, bg=C["bg1"], pady=6)
        ribbon.grid(row=0, column=0, columnspan=2, sticky="ew")

        self._btn_run = self._mk_btn(ribbon, "▶  INITIALIZE ENGINE", C["green"], self.toggle_engine)
        self._btn_run.pack(side="left", padx=8)
        self._btn_pause = self._mk_btn(ribbon, "⏸  PAUSE", C["warn"], self.toggle_pause, state="disabled")
        self._btn_pause.pack(side="left", padx=4)
        self._mk_btn(ribbon, "↺  RESET", C["danger"], self.reset_all).pack(side="left", padx=4)
        self._mk_btn(ribbon, "⬇  EXPORT", C["accent"], self.export_stats).pack(side="left", padx=4)

        tk.Label(ribbon, text="SPEED", bg=C["bg1"], fg=C["text2"],
                 font=("Consolas", 9)).pack(side="left", padx=(16, 4))
        self._mk_btn(ribbon, "−", C["border2"], lambda: self._change_speed(-1)).pack(side="left")
        self._speed_lbl = tk.Label(ribbon, text="1×", bg=C["bg1"], fg=C["text0"],
                                   font=("Consolas", 9, "bold"), width=3)
        self._speed_lbl.pack(side="left")
        self._mk_btn(ribbon, "+", C["border2"], lambda: self._change_speed(1)).pack(side="left")

        self._status_dot = tk.Label(ribbon, text="●", fg=C["text2"], bg=C["bg1"],
                                    font=("Consolas", 12))
        self._status_dot.pack(side="right", padx=(0, 4))
        self._status_lbl = tk.Label(ribbon, text="IDLE", fg=C["text2"], bg=C["bg1"],
                                    font=("Consolas", 9, "bold"))
        self._status_lbl.pack(side="right", padx=(0, 8))

        self._elapsed_lbl = tk.Label(ribbon, text="00:00", fg=C["accent"], bg=C["bg1"],
                                     font=("Consolas", 9))
        self._elapsed_lbl.pack(side="right", padx=8)
        tk.Label(ribbon, text="ELAPSED", bg=C["bg1"], fg=C["text2"],
                 font=("Consolas", 8)).pack(side="right")

        paned = tk.PanedWindow(self, orient="horizontal", bg=C["bg0"], sashwidth=4,
                               sashrelief="flat", sashpad=0)
        paned.grid(row=1, column=0, sticky="nsew")
        self.rowconfigure(1, weight=1)
        self.columnconfigure(0, weight=1)

        canvas_frame = tk.Frame(paned, bg=C["bg0"])
        paned.add(canvas_frame, minsize=600)
        canvas_frame.rowconfigure(1, weight=1)
        canvas_frame.columnconfigure(0, weight=1)

        ch = tk.Frame(canvas_frame, bg=C["bg1"], pady=4)
        ch.grid(row=0, column=0, sticky="ew")
        tk.Label(ch, text=f"PROTOCOL: {self.proto.upper()}", fg=C["accent"],
                 bg=C["bg1"], font=("Consolas", 9, "bold")).pack(side="left", padx=10)
        self._inflight_lbl = tk.Label(ch, text="IN-FLIGHT: 0", fg=C["text1"],
                                      bg=C["bg1"], font=("Consolas", 9))
        self._inflight_lbl.pack(side="left", padx=10)
        self._win_lbl = tk.Label(ch, text="WIN: —", fg=C["warn"],
                                 bg=C["bg1"], font=("Consolas", 9))
        self._win_lbl.pack(side="left", padx=10)

        self.canvas = tk.Canvas(canvas_frame, bg=C["bg0"], highlightthickness=0)
        self.canvas.grid(row=1, column=0, sticky="nsew")
        self.canvas.bind("<Configure>", lambda e: self._draw_static())
        self.canvas.bind("<Motion>", self._on_mouse_move)
        self.canvas.bind("<Leave>", lambda e: self._hide_tooltip())

        self._tooltip = tk.Toplevel(self)
        self._tooltip.withdraw()
        self._tooltip.overrideredirect(True)
        self._tooltip.configure(bg=C["bg2"])
        self._tt_var = tk.StringVar()
        tk.Label(self._tooltip, textvariable=self._tt_var,
                 bg=C["bg2"], fg=C["text0"], font=("Consolas", 9),
                 justify="left", padx=8, pady=6).pack()

        right = tk.Frame(paned, bg=C["bg1"], width=220)
        paned.add(right, minsize=200)
        right.columnconfigure(0, weight=1)

        cw_frame = tk.LabelFrame(right, text=" Congestion Window ", bg=C["bg1"],
                                  fg=C["accent"], font=("Consolas", 8, "bold"),
                                  bd=1, relief="flat",
                                  highlightbackground=C["border"], highlightthickness=1)
        cw_frame.grid(row=0, column=0, sticky="ew", padx=8, pady=(8, 4))
        self._cwnd_canvas = tk.Canvas(cw_frame, bg=C["bg2"], height=90,
                                      highlightthickness=0)
        self._cwnd_canvas.pack(fill="x", padx=4, pady=4)
        self._cwnd_val_lbl = tk.Label(cw_frame, text="cwnd: —", fg=C["accent"],
                                       bg=C["bg1"], font=("Consolas", 9))
        self._cwnd_val_lbl.pack(pady=2)

        state_frame = tk.LabelFrame(right, text=" TCP State ", bg=C["bg1"],
                                     fg=C["accent"], font=("Consolas", 8, "bold"),
                                     bd=1, relief="flat",
                                     highlightbackground=C["border"], highlightthickness=1)
        state_frame.grid(row=1, column=0, sticky="ew", padx=8, pady=4)
        self._state_lbl = tk.Label(state_frame, text="● SLOW START", fg=C["accent"],
                                    bg=C["bg1"], font=("Consolas", 9, "bold"))
        self._state_lbl.grid(row=0, column=0, columnspan=2, padx=8, pady=4)
        for i, (label, key) in enumerate([("cwnd", "cwnd"), ("ssthresh", "ssth"),
                                            ("dup ACKs", "dups"), ("base seq", "base")]):
            tk.Label(state_frame, text=label, fg=C["text2"], bg=C["bg1"],
                     font=("Consolas", 8)).grid(row=1+i//2, column=i%2*2, padx=6, pady=2, sticky="w")
        self._tp = {}
        for i, key in enumerate(["cwnd", "ssth", "dups", "base"]):
            v = tk.StringVar(value="—")
            self._tp[key] = v
            tk.Label(state_frame, textvariable=v, fg=C["text0"], bg=C["bg1"],
                     font=("Consolas", 9, "bold")).grid(row=1+i//2, column=i%2*2+1,
                                                        padx=6, pady=2, sticky="e")

        stat_frame = tk.LabelFrame(right, text=" Live Statistics ", bg=C["bg1"],
                                    fg=C["accent"], font=("Consolas", 8, "bold"),
                                    bd=1, relief="flat",
                                    highlightbackground=C["border"], highlightthickness=1)
        stat_frame.grid(row=2, column=0, sticky="ew", padx=8, pady=4)
        self._stat_lbls = {}
        stat_defs = [
            ("Sent",         "sent",      C["accent"]),
            ("Received",     "recv",      C["green"]),
            ("Data Dropped", "data_drop", C["danger"]),
            ("Corrupted",    "corrupted", C["purple"]),
            ("Timeouts",     "timeouts",  C["warn"]),
            ("Retransmit",   "retrans",   C["orange"]),
            ("Efficiency",   "eff",       C["green"]),
        ]
        for i, (lbl, key, color) in enumerate(stat_defs):
            tk.Label(stat_frame, text=lbl, fg=C["text2"], bg=C["bg1"],
                     font=("Consolas", 8)).grid(row=i, column=0, sticky="w", padx=8, pady=2)
            v = tk.StringVar(value="0")
            self._stat_lbls[key] = v
            tk.Label(stat_frame, textvariable=v, fg=color, bg=C["bg1"],
                     font=("Consolas", 9, "bold"), anchor="e", width=8).grid(
                row=i, column=1, sticky="e", padx=8)

        hm_frame = tk.LabelFrame(right, text=" Packet Fate Heatmap ", bg=C["bg1"],
                                   fg=C["accent"], font=("Consolas", 8, "bold"),
                                   bd=1, relief="flat",
                                   highlightbackground=C["border"], highlightthickness=1)
        hm_frame.grid(row=3, column=0, sticky="ew", padx=8, pady=4)
        self._hm_canvas = tk.Canvas(hm_frame, bg=C["bg2"], height=30,
                                     highlightthickness=0)
        self._hm_canvas.pack(fill="x", padx=4, pady=4)
        tk.Label(hm_frame, text="■ OK  ■ Lost  ■ Corrupt",
                 fg=C["text2"], bg=C["bg1"], font=("Consolas", 7)).pack(pady=(0, 4))

        log_frame = tk.LabelFrame(right, text=" Event Log ", bg=C["bg1"],
                                   fg=C["accent"], font=("Consolas", 8, "bold"),
                                   bd=1, relief="flat",
                                   highlightbackground=C["border"], highlightthickness=1)
        log_frame.grid(row=4, column=0, sticky="nsew", padx=8, pady=(4, 8))
        right.rowconfigure(4, weight=1)

        log_top = tk.Frame(log_frame, bg=C["bg1"])
        log_top.pack(fill="x")
        self._mk_btn(log_top, "Clear", C["border2"], self._clear_log,
                     small=True).pack(side="right", padx=4, pady=2)

        self._log = tk.Text(log_frame, bg="#010409", fg=C["text1"],
                             font=("Consolas", 8), state="disabled", wrap="word",
                             bd=0, highlightthickness=0, spacing1=1)
        self._log.pack(fill="both", expand=True, padx=4, pady=(0, 4))
        self._log.tag_config("ok",     foreground=C["green"])
        self._log.tag_config("err",    foreground=C["danger"])
        self._log.tag_config("warn",   foreground=C["warn"])
        self._log.tag_config("info",   foreground=C["accent"])
        self._log.tag_config("purple", foreground=C["purple"])
        sb = ttk.Scrollbar(log_frame, command=self._log.yview)
        self._log["yscrollcommand"] = sb.set

    def _mk_btn(self, parent, text, color, cmd, state="normal", small=False):
        font = ("Consolas", 8 if small else 9, "bold")
        pad = 4 if small else 8
        b = tk.Button(parent, text=text, bg=C["bg3"], fg=color,
                      activebackground=C["bg2"], activeforeground=color,
                      font=font, relief="flat", bd=0, cursor="hand2",
                      command=cmd, padx=pad, pady=3, state=state,
                      highlightthickness=1, highlightbackground=C["border2"])
        return b

    def _get_speed(self):
        return SPEEDS[self.speed_idx]

    def _change_speed(self, d):
        self.speed_idx = max(0, min(len(SPEEDS)-1, self.speed_idx+d))
        self._speed_lbl.config(text=f"{SPEEDS[self.speed_idx]}×")

    def _win_limit(self):
        if self.proto == "Stop-and-Wait":
            return 1
        if self.proto == "TCP Reno":
            return max(1, int(self.cwnd))
        return max(1, int(self.svars["win_size"].get()))

    def _s(self, key):
        return self.svars[key].get()

    def _draw_static(self):
        c = self.canvas
        c.delete("static")
        W = c.winfo_width() or 600
        H = c.winfo_height() or 400
        cy = H // 2

        for gx in range(0, W, 30):
            for gy in range(0, H, 30):
                c.create_oval(gx-1, gy-1, gx+1, gy+1,
                              fill=C["border"], outline="", tags="static")

        c.create_line(180, cy-60, W-180, cy-60,
                      fill=C["border2"], dash=(6, 6), tags="static")
        c.create_line(180, cy+60, W-180, cy+60,
                      fill=C["border2"], dash=(6, 6), tags="static")
        c.create_text(W//2, cy-70, text="DATA CHANNEL", fill=C["text2"],
                      font=("Consolas", 8), tags="static")
        c.create_text(W//2, cy+52, text="ACK CHANNEL", fill=C["text2"],
                      font=("Consolas", 8), tags="static")

        self._draw_node(c, 20, cy-80, 140, 160, C["accent"], "TRANSMITTER", "TX")
        self._draw_node(c, W-160, cy-80, 140, 160, C["green"], "RECEIVER", "RX")

        self._draw_window_slots()
        self._update_stat_ui()
        self._draw_heatmap()

    def _draw_node(self, c, x, y, w, h, color, label, short):
        for i in range(3, 0, -1):
            c.create_rectangle(x-i, y-i, x+w+i, y+h+i,
                                outline=color, width=0.5, tags="static")
        c.create_rectangle(x, y, x+w, y+h, outline=color,
                           fill=C["bg0"], width=1.5, tags="static")
        cs = 10
        for (cx2, cy2) in [(x, y), (x+w, y), (x, y+h), (x+w, y+h)]:
            dx = cs if cx2 == x else -cs
            dy = cs if cy2 == y else -cs
            c.create_line(cx2+dx, cy2, cx2, cy2, fill=color, width=2, tags="static")
            c.create_line(cx2, cy2, cx2, cy2+dy, fill=color, width=2, tags="static")
        c.create_text(x+w//2, y+15, text=label, fill=color,
                      font=("Consolas", 10, "bold"), tags="static")
        c.create_text(x+w//2, y+h-10, text=short, fill=C["text1"],
                      font=("Consolas", 8), tags="static")

    def _draw_window_slots(self):
        c = self.canvas
        c.delete("slots")
        W = c.winfo_width() or 600
        H = c.winfo_height() or 400
        cy = H // 2
        limit = self._win_limit()

        for i in range(min(limit, 6)):
            s = self.base_seq + i
            y = cy - 72 + i * 22
            if y > cy + 65:
                break
            sent = s < self.next_seq
            acked = (self.proto == "SR" and s in self.sr_acked) or (
                self.proto != "SR" and s < self.base_seq)
            col = C["green"] if acked else (C["warn"] if sent else C["border2"])
            self._draw_slot(c, 30, y, 120, 18, col, f"PKT {s}", sent)

        rx_base = self.recv_base if self.proto == "SR" else self.expected_seq
        rx_limit = min(limit, 4) if self.proto == "SR" else 1
        for i in range(rx_limit):
            s = rx_base + i
            y = cy - 40 + i * 22
            if y > cy + 65:
                break
            has = self.sr_buf.get(s, False)
            col = C["green"] if has else C["border2"]
            self._draw_slot(c, W-150, y, 120, 18, col, f"SLOT {s}", has)

        self._win_lbl.config(text=f"WIN: {limit}  BASE: {self.base_seq}  NEXT: {self.next_seq}")
        self._inflight_lbl.config(text=f"IN-FLIGHT: {self.next_seq - self.base_seq}")

    def _draw_slot(self, c, x, y, w, h, color, text, active):
        fill_color = color if active else C["bg3"]
        text_color = C["bg0"] if active else C["text2"]
        c.create_rectangle(x, y, x+w, y+h, fill=fill_color,
                           outline=color, width=1, tags="slots")
        c.create_text(x+w//2, y+h//2, text=text,
                      fill=text_color,
                      font=("Consolas", 8, "bold" if active else "normal"), tags="slots")

    def _draw_heatmap(self):
        c = self._hm_canvas
        c.delete("all")
        W = c.winfo_width() or 240
        n = len(self.heatmap)
        cw = max(1, (W - 8) // n)
        colors = [C["green"], C["danger"], C["warn"]]
        for i, v in enumerate(self.heatmap):
            x0 = 4 + i * cw
            col = colors[v] if v < len(colors) else C["green"]
            c.create_rectangle(x0, 3, x0+cw-1, 27, fill=col, outline="")

    def _render_cwnd_chart(self):
        c = self._cwnd_canvas
        c.delete("all")
        W = c.winfo_width() or 240
        H = 90
        pts = list(self.cwnd_history)
        hi = max(max(pts), self.ssthresh + 2, 4)

        coords = []
        for i, v in enumerate(pts):
            x = (i / (len(pts)-1)) * W
            y = H - (v / hi) * (H - 10) - 5
            coords.extend([x, y])
        if len(coords) >= 4:
            poly = coords + [W, H, 0, H]
            c.create_polygon(poly, fill="#003344", outline="")
            c.create_line(coords, fill=C["accent"], width=1.5, smooth=True)

        ssy = H - (self.ssthresh / hi) * (H - 10) - 5
        c.create_line(0, ssy, W, ssy, fill=C["danger"], dash=(4, 4), width=1)
        c.create_text(3, ssy-6, text=f"ss={self.ssthresh}", fill=C["danger"],
                      font=("Consolas", 7), anchor="w")

        state_label = self.tcp_state if self.proto == "TCP Reno" else "FIXED"
        c.create_text(W-3, 8, text=state_label, fill=C["accent"],
                      font=("Consolas", 7), anchor="e")

        val = self.cwnd if self.proto == "TCP Reno" else self._s("win_size")
        self._cwnd_val_lbl.config(text=f"cwnd: {val:.1f}")

    def toggle_engine(self):
        if not self.running:
            self.running = True
            self.paused = False
            self.start_time = time.time()
            self._btn_run.config(text="■  SHUTDOWN ENGINE", fg=C["danger"])
            self._btn_pause.config(state="normal")
            self._status_dot.config(fg=C["green"])
            self._status_lbl.config(text="RUNNING", fg=C["green"])
            self._log_event(f"ENGINE START: {self.proto}", "info")
            self._engine_tick()
            self._update_elapsed()
        else:
            self.running = False
            if self._engine_job:
                self.after_cancel(self._engine_job)
                self._engine_job = None
            self._btn_run.config(text="▶  INITIALIZE ENGINE", fg=C["green"])
            self._btn_pause.config(state="disabled")
            self._status_dot.config(fg=C["text2"])
            self._status_lbl.config(text="IDLE", fg=C["text2"])
            self._log_event("ENGINE STOPPED", "warn")

    def toggle_pause(self):
        self.paused = not self.paused
        if self.paused:
            self._btn_pause.config(text="▶  RESUME", fg=C["green"])
            self._status_lbl.config(text="PAUSED", fg=C["warn"])
            self._status_dot.config(fg=C["warn"])
        else:
            self._btn_pause.config(text="⏸  PAUSE", fg=C["warn"])
            self._status_lbl.config(text="RUNNING", fg=C["green"])
            self._status_dot.config(fg=C["green"])
            self._engine_tick()

    def reset_all(self):
        self.base_seq = self.next_seq = self.expected_seq = self.recv_base = 0
        self.cwnd = 1.0
        self.ssthresh = 32
        self.dup_acks = 0
        self.tcp_state = "SLOW_START"
        self.sr_acked.clear()
        self.sr_buf.clear()
        self.sr_timers.clear()
        self.timer_start = time.time()
        self.heatmap = [0] * 40
        self.cwnd_history = collections.deque([0]*120, maxlen=120)
        for p in self.packets:
            p.destroy()
        self.packets.clear()
        for k in self.stats:
            self.stats[k] = 0
        self._update_stat_ui()
        self._draw_static()
        self._log_event("HARD RESET", "err")

    def _engine_tick(self):
        if not self.running or self.paused:
            return
        limit = self._win_limit()
        if self.next_seq < self.base_seq + limit and self.next_seq < 99999:
            self._fire_pkt(self.next_seq)
            if self.base_seq == self.next_seq:
                self.timer_start = time.time()
            if self.proto == "SR":
                self.sr_timers[self.next_seq] = time.time()
            self.next_seq += 1
        self._check_timers()
        self._update_cwnd_history()
        self._update_stat_ui()
        self._update_tcp_state_ui()
        interval = max(30, int(80 / self._get_speed()))
        self._engine_job = self.after(interval, self._engine_tick)

    def _fire_pkt(self, seq):
        W = self.canvas.winfo_width() or 600
        H = self.canvas.winfo_height() or 400
        cy = H // 2
        lost = random.random() < self._s("loss") / 100
        mangled = not lost and random.random() < self._s("ber") / 100
        delay_s = max(0.5, self._s("latency") / 1000.0)
        base_speed = 1.0 / delay_s

        self.heatmap.pop(0)
        self.heatmap.append(1 if lost else 2 if mangled else 0)
        self.stats["sent"] += 1

        def on_arrive():
            self._on_pkt_arrive(seq, mangled)

        p = MovingPacket(
            self.canvas, 180, cy-60, W-180, cy-60, seq, False,
            lost=lost, corrupted=mangled,
            base_speed=base_speed,
            on_arrive=on_arrive if not lost else None,
        )
        if lost:
            self.stats["data_drop"] += 1
        elif mangled:
            p.on_arrive = lambda: (
                self.stats.__setitem__("corrupted", self.stats["corrupted"]+1),
                self._log_event(f"BER: PKT {seq} corrupted", "purple")
            )
        self.packets.append(p)

    def _on_pkt_arrive(self, seq, mangled):
        if mangled:
            return
        if self.proto in ("Stop-and-Wait", "GBN", "TCP Reno"):
            if seq == self.expected_seq:
                self.expected_seq += 1
                self.stats["recv"] += 1
                self._log_event(f"RECV: PKT {seq} in-order", "ok")
            else:
                self._log_event(f"OOO: PKT {seq} rejected, want {self.expected_seq}", "warn")
            self._send_ack(self.expected_seq)
        else: 
            wl = int(self._s("win_size"))
            if self.recv_base <= seq < self.recv_base + wl:
                if seq not in self.sr_buf:
                    self.sr_buf[seq] = True
                    self.stats["recv"] += 1
                self._send_ack(seq)
                while self.recv_base in self.sr_buf:
                    self.recv_base += 1
            elif seq < self.recv_base:
                self._send_ack(seq)
            self._log_event(f"SR: PKT {seq} buffered", "ok")
        self._update_stat_ui()

    def _send_ack(self, num):
        W = self.canvas.winfo_width() or 600
        H = self.canvas.winfo_height() or 400
        cy = H // 2
        ack_lost = random.random() < self._s("ack_loss") / 100
        delay_s = max(0.5, self._s("latency") / 1000.0)
        base_speed = 1.0 / delay_s

        def on_ack():
            self._on_ack(num)

        p = MovingPacket(
            self.canvas, W-180, cy+60, 180, cy+60, num, True,
            lost=ack_lost,
            base_speed=base_speed,
            on_arrive=on_ack if not ack_lost else None,
        )
        if ack_lost:
            self.stats["ack_drop"] += 1
            self._log_event(f"ACK {num} LOST", "err")
        self.packets.append(p)

    def _on_ack(self, num):
        if not self.running:
            return
        if self.proto == "TCP Reno":
            if num > self.base_seq:
                if self.cwnd < self.ssthresh:
                    self.cwnd += 1.0
                    self.tcp_state = "SLOW_START"
                else:
                    self.cwnd += 1.0 / math.floor(self.cwnd)
                    self.tcp_state = "CONG_AVOID"
                self.base_seq = num
                self.timer_start = time.time()
                self.dup_acks = 0
                self._log_event(f"ACK {num}: cwnd→{self.cwnd:.1f}", "info")
            elif num == self.base_seq:
                self.dup_acks += 1
                if self.dup_acks == 3:
                    self._log_event("3x Dup-ACK → Fast Retransmit", "warn")
                    self.ssthresh = max(int(self.cwnd / 2), 2)
                    self.cwnd = float(self.ssthresh)
                    self.tcp_state = "FAST_RECOV"
                    self.next_seq = self.base_seq
                    self.stats["retrans"] += 1
        elif self.proto in ("GBN", "Stop-and-Wait"):
            if num > self.base_seq:
                self.base_seq = num
                self.timer_start = time.time()
                self._log_event(f"ACK {num}: base→{self.base_seq}", "info")
        else: 
            if self.base_seq <= num < self.next_seq:
                self.sr_acked.add(num)
                while self.base_seq in self.sr_acked:
                    self.base_seq += 1
                self._log_event(f"SR ACK {num}", "info")
        self._update_stat_ui()

    def _check_timers(self):
        rto = 4.5
        if self.base_seq < self.next_seq and (time.time() - self.timer_start) > rto:
            self._log_event(f"TIMEOUT: base={self.base_seq} unacked", "err")
            self.stats["timeouts"] += 1
            self.stats["retrans"] += 1
            if self.proto == "TCP Reno":
                self.ssthresh = max(int(self.cwnd / 2), 2)
                self.cwnd = 1.0
                self.tcp_state = "SLOW_START"
            self.next_seq = self.base_seq
            self.timer_start = time.time()

    def _anim_loop(self):
        dt = 0.016
        current_speed = self._get_speed()
        self.packets = [p for p in self.packets if not p.done]
        for p in self.packets:
            p.step(dt * current_speed)
        self._draw_window_slots()
        self._draw_heatmap()
        self._render_cwnd_chart()
        self._anim_job = self.after(16, self._anim_loop)

    def _update_stat_ui(self):
        for k in ("sent", "recv", "data_drop", "corrupted", "timeouts", "retrans"):
            if k in self._stat_lbls:
                self._stat_lbls[k].set(str(self.stats[k]))
        eff = int(self.stats["recv"] / max(1, self.stats["sent"]) * 100)
        self._stat_lbls["eff"].set(f"{eff}%")

    def _update_cwnd_history(self):
        val = self.cwnd if self.proto == "TCP Reno" else self._s("win_size")
        self.cwnd_history.append(val)

    def _update_tcp_state_ui(self):
        state_map = {
            "SLOW_START": ("● SLOW START", C["accent"]),
            "CONG_AVOID": ("● CONG AVOID", C["green"]),
            "FAST_RECOV": ("● FAST RECOV", C["warn"]),
        }
        label, color = state_map.get(self.tcp_state, ("● FIXED", C["text1"]))
        if self.proto != "TCP Reno":
            label, color = "● FIXED WINDOW", C["text1"]
        self._state_lbl.config(text=label, fg=color)
        self._tp["cwnd"].set(f"{self.cwnd:.1f}")
        self._tp["ssth"].set(str(self.ssthresh))
        self._tp["dups"].set(str(self.dup_acks))
        self._tp["base"].set(str(self.base_seq))

    def _update_elapsed(self):
        if not self.running:
            return
        elapsed = int(time.time() - self.start_time)
        m, s = divmod(elapsed, 60)
        self._elapsed_lbl.config(text=f"{m:02d}:{s:02d}")
        self.after(1000, self._update_elapsed)

    def _log_event(self, text, tag=""):
        self._log.config(state="normal")
        ts = datetime.now().strftime("%H:%M:%S")
        start = self._log.index("end-1c")
        self._log.insert("end", f"[{ts}] {text}\n")
        if tag:
            self._log.tag_add(tag, f"{start} linestart", f"{start} lineend")
        self._log.see("end")
        self._log.config(state="disabled")
        lines = int(self._log.index("end-1c").split(".")[0])
        if lines > 300:
            self._log.config(state="normal")
            self._log.delete("1.0", "50.0")
            self._log.config(state="disabled")

    def _clear_log(self):
        self._log.config(state="normal")
        self._log.delete("1.0", "end")
        self._log.config(state="disabled")

    def _on_mouse_move(self, event):
        found = None
        for p in self.packets:
            if abs(p.cx - event.x) < 18 and abs(p.cy - event.y) < 18:
                found = p
                break
        if found:
            kind = "ACK" if found.is_ack else "PKT"
            status = ("LOST" if found.lost else
                      "CORRUPT" if found.corrupted else "OK")
            direction = "RX→TX" if found.is_ack else "TX→RX"
            text = (f"{kind} #{found.seq}\n"
                    f"Status : {status}\n"
                    f"Dir    : {direction}\n"
                    f"Prog   : {int(found.progress*100)}%")
            self._tt_var.set(text)
            x = self.canvas.winfo_rootx() + event.x + 16
            y = self.canvas.winfo_rooty() + event.y - 20
            self._tooltip.geometry(f"+{x}+{y}")
            self._tooltip.deiconify()
        else:
            self._hide_tooltip()

    def _hide_tooltip(self):
        self._tooltip.withdraw()

    def export_stats(self):
        data = {
            "protocol": self.proto,
            "timestamp": datetime.now().isoformat(),
            "settings": {k: self.svars[k].get() for k in self.svars},
            "statistics": dict(self.stats),
            "tcp": {"cwnd": self.cwnd, "ssthresh": self.ssthresh,
                    "dup_acks": self.dup_acks, "state": self.tcp_state},
            "efficiency_pct": round(self.stats["recv"] / max(1, self.stats["sent"]) * 100, 1),
        }
        path = filedialog.asksaveasfilename(
            defaultextension=".json",
            filetypes=[("JSON", "*.json")],
            initialfile=f"protolab_{self.proto.replace(' ','_')}_{int(time.time())}.json",
        )
        if path:
            with open(path, "w") as f:
                json.dump(data, f, indent=2)

    def apply_preset(self, preset: dict):
        for k, v in preset.items():
            if k in self.svars:
                self.svars[k].set(v)

class ProtoLabApp:
    def __init__(self, root: tk.Tk):
        self.root = root
        root.title("PROTOLAB v2 — Network Protocol Emulator")
        root.configure(bg=C["bg0"])

        try:
            root.state("zoomed")
        except Exception:
            try:
                root.attributes("-fullscreen", True)
            except Exception:
                root.geometry("1280x800")

        root.bind("<Escape>", lambda e: root.destroy())
        self._apply_styles()

        self.svars = {
            "ber":      tk.DoubleVar(value=1),
            "loss":     tk.DoubleVar(value=8),
            "ack_loss": tk.DoubleVar(value=4),
            "latency":  tk.DoubleVar(value=1200),
            "jitter":   tk.DoubleVar(value=150),
            "win_size": tk.DoubleVar(value=10),
        }

        self._build_ui()

    def _apply_styles(self):
        s = ttk.Style()
        s.theme_use("clam")
        s.configure("Dark.TFrame", background=C["bg0"])
        s.configure("TFrame", background=C["bg0"])
        s.configure("TLabel", background=C["bg0"], foreground=C["text0"])
        s.configure("TNotebook", background=C["bg1"], borderwidth=0, tabmargins=[0, 0, 0, 0])
        s.configure("TNotebook.Tab", background=C["bg3"], foreground=C["text1"],
                    padding=[16, 8], font=("Consolas", 9, "bold"))
        s.map("TNotebook.Tab",
              background=[("selected", C["bg0"])],
              foreground=[("selected", C["accent"])])
        s.configure("TLabelframe", background=C["bg1"], foreground=C["accent"])
        s.configure("TLabelframe.Label", background=C["bg1"], foreground=C["accent"],
                    font=("Consolas", 8, "bold"))
        s.configure("TScale", background=C["bg0"], troughcolor=C["bg3"],
                    sliderlength=14, sliderrelief="flat")

    def _build_ui(self):
        topbar = tk.Frame(self.root, bg=C["bg1"], pady=6)
        topbar.pack(fill="x", side="top")

        tk.Label(topbar, text="PROTO", fg=C["accent"], bg=C["bg1"],
                 font=("Consolas", 14, "bold")).pack(side="left", padx=(14, 0))
        tk.Label(topbar, text="LAB", fg=C["text1"], bg=C["bg1"],
                 font=("Consolas", 14)).pack(side="left")
        tk.Label(topbar, text="v2", fg=C["text2"], bg=C["bg1"],
                 font=("Consolas", 9)).pack(side="left", padx=(2, 16))

        tk.Frame(topbar, bg=C["border"], width=1).pack(side="left", fill="y", pady=4, padx=4)

        tk.Label(topbar, text="High-Fidelity Network Protocol Emulator",
                 fg=C["text2"], bg=C["bg1"], font=("Consolas", 9)).pack(side="left", padx=10)

        tk.Label(topbar, text="ESC to quit", fg=C["text2"], bg=C["bg1"],
                 font=("Consolas", 8)).pack(side="right", padx=14)

        paned = tk.PanedWindow(self.root, orient="horizontal", bg=C["bg0"],
                               sashwidth=5, sashrelief="flat")
        paned.pack(fill="both", expand=True)

        left = tk.Frame(paned, bg=C["bg1"], width=220)
        paned.add(left, minsize=200)
        left.columnconfigure(0, weight=1)

        self._build_slider_panel(left)
        self._build_preset_panel(left)

        self.nb = ttk.Notebook(paned)
        paned.add(self.nb, minsize=600)

        self.engines = {}
        for proto in PROTOCOL_NAMES:
            engine = ProtocolEngine(self.nb, proto, self.svars)
            self.engines[proto] = engine
            tab_name = {"Stop-and-Wait": "  S&W  ", "GBN": "  GBN  ",
                        "SR": "   SR  ", "TCP Reno": " TCP RENO "}[proto]
            self.nb.add(engine, text=tab_name)

        self._build_bottombar()

    def _build_slider_panel(self, parent):
        frame = tk.LabelFrame(parent, text=" Channel Parameters ", bg=C["bg1"],
                               fg=C["accent"], font=("Consolas", 8, "bold"),
                               bd=1, relief="flat",
                               highlightbackground=C["border"], highlightthickness=1)
        frame.grid(row=0, column=0, sticky="ew", padx=8, pady=(8, 4))

        params = [
            ("Bit Error Rate %",   "ber",      0,    15,   0.5),
            ("Packet Loss %",      "loss",     0,    40,   1),
            ("ACK Loss %",         "ack_loss", 0,    30,   1),
            ("Prop. Delay ms",     "latency",  100,  4000, 50),
            ("Jitter ±ms",         "jitter",   0,    800,  10),
            ("Window Size N",      "win_size", 1,    48,   1),
        ]
        for row, (label, key, lo, hi, step) in enumerate(params):
            tk.Label(frame, text=label, fg=C["text1"], bg=C["bg1"],
                     font=("Consolas", 8)).grid(row=row*2, column=0, sticky="w",
                                                  padx=8, pady=(6, 0))
            val_lbl = tk.Label(frame, fg=C["accent"], bg=C["bg1"],
                                font=("Consolas", 9, "bold"), width=6, anchor="e")
            val_lbl.grid(row=row*2, column=1, sticky="e", padx=8)

            var = self.svars[key]

            def make_cb(v=var, lbl=val_lbl, k=key):
                def cb(*_):
                    raw = v.get()
                    lbl.config(text=f"{raw:.1f}" if k == "ber" else f"{int(raw)}")
                return cb

            cb = make_cb()
            var.trace_add("write", cb)
            cb() 

            sl = ttk.Scale(frame, from_=lo, to=hi, variable=var, orient="horizontal")
            sl.grid(row=row*2+1, column=0, columnspan=2, sticky="ew", padx=8, pady=(0, 2))

        frame.columnconfigure(0, weight=1)

    def _build_preset_panel(self, parent):
        frame = tk.LabelFrame(parent, text=" Scenario Presets ", bg=C["bg1"],
                               fg=C["accent"], font=("Consolas", 8, "bold"),
                               bd=1, relief="flat",
                               highlightbackground=C["border"], highlightthickness=1)
        frame.grid(row=1, column=0, sticky="ew", padx=8, pady=4)

        icons = ["✦", "📶", "📱", "🛰", "💀", "🔴"]
        for i, (name, preset) in enumerate(PRESETS.items()):
            icon = icons[i] if i < len(icons) else "●"
            btn = tk.Button(frame, text=f"{icon} {name}", bg=C["bg3"], fg=C["purple"],
                            activebackground=C["bg2"], activeforeground=C["purple"],
                            font=("Consolas", 8), relief="flat", bd=0, cursor="hand2",
                            padx=6, pady=3,
                            highlightthickness=1, highlightbackground=C["border"],
                            command=lambda p=preset: self._apply_preset(p))
            btn.grid(row=i, column=0, sticky="ew", padx=6, pady=2)
        frame.columnconfigure(0, weight=1)

    def _build_bottombar(self):
        bar = tk.Frame(self.root, bg=C["bg1"], pady=4)
        bar.pack(fill="x", side="bottom")

        tk.Label(bar, text="PROTOLAB v2  |  Stop-and-Wait · GBN · SR · TCP Reno",
                 fg=C["text2"], bg=C["bg1"], font=("Consolas", 8)).pack(side="left", padx=12)
        tk.Label(bar, text="Hover packets for info  |  ESC to quit",
                 fg=C["text2"], bg=C["bg1"], font=("Consolas", 8)).pack(side="right", padx=12)

    def _apply_preset(self, preset: dict):
        for k, v in preset.items():
            if k in self.svars:
                self.svars[k].set(v)

if __name__ == "__main__":
    root = tk.Tk()
    app = ProtoLabApp(root)
    root.mainloop()