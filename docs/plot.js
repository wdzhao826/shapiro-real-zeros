(() => {
  "use strict";

  const plot = document.getElementById("plot");
  const slider = document.getElementById("n");
  const end = Math.PI / 5;
  const g = (x, B) => 2 * Math.cos(B * x) - Math.exp(-x) - Math.exp(x) / 2;

  // Each half-period brackets one simple zero. Locate it independently
  // of the sample points used to draw the curve.
  function zero(j, n, B) {
    let a = end * j / n;
    let b = end * (j + 1) / n;
    const positiveLeft = j % 2 === 0;
    for (let i = 0; i < 54; i++) {
      const mid = (a + b) / 2;
      if ((g(mid, B) > 0) === positiveLeft) a = mid;
      else b = mid;
    }
    return (a + b) / 2;
  }

  function svg(tag, attrs, text) {
    const el = document.createElementNS("http://www.w3.org/2000/svg", tag);
    for (const [key, value] of Object.entries(attrs)) el.setAttribute(key, value);
    if (text !== undefined) el.textContent = text;
    return el;
  }

  function draw(n, B, roots, width) {
    const height = Math.max(208, Math.min(272, Math.round(width * 0.32)));
    const left = 32, right = width - 21, bottom = height - 30;
    const span = right - left;
    const X = x => left + span * x / end;
    const Y = y => 8 + (bottom - 8) * (0.9 - y) / 4.8;
    const layer = svg("g", {
      "font-family": "system-ui, sans-serif",
      "font-size": width < 500 ? 12 : 13,
      fill: "#526379"
    });
    const grid = "#dde4e9";
    const ticks = width < 260 ? ["0", "π/10", "π/5"] : ["0", "π/20", "π/10", "3π/20", "π/5"];
    ticks.forEach((label, i) => {
      const x = left + span * i / (ticks.length - 1);
      layer.append(
        svg("line", { x1: x, x2: x, y1: 8, y2: bottom, stroke: grid }),
        svg("text", { x, y: bottom + 20, "text-anchor": "middle" }, label)
      );
    });
    for (let k = 0; k <= 3; k++) {
      const y = Y(-k);
      layer.append(
        svg("line", {
          x1: left, x2: right, y1: y, y2: y,
          stroke: k ? grid : "#8294a5", "stroke-dasharray": k ? "none" : "5 4"
        }),
        svg("text", { x: left - 9, y: y + 4, "text-anchor": "end" }, k ? "−" + k : "0")
      );
    }

    const samples = Math.max(width, 64 * n);
    const points = [];
    for (let i = 0; i <= samples; i++) {
      const x = end * i / samples;
      points.push(X(x).toFixed(2) + "," + Y(g(x, B)).toFixed(2));
    }
    layer.append(svg("polyline", {
      points: points.join(" "), fill: "none", stroke: "#173e62",
      "stroke-width": span / n < 30 ? 1.7 : 2.3,
      "stroke-linejoin": "round", "stroke-linecap": "round"
    }));
    const radius = Math.min(4.8, 0.16 * span / n);
    roots.forEach(x => {
      const dot = svg("circle", {
        cx: X(x), cy: Y(0), r: radius,
        fill: "#c34425", stroke: "#fff", "stroke-width": radius * 0.36
      });
      dot.append(svg("title", {}, "x ≈ " + x.toFixed(7)));
      layer.append(dot);
    });

    const title = "g(x) = 2 cos(" + B + "x) − exp(−x) − exp(x)/2";
    const desc = n + (n === 1 ? " simple zero" : " simple zeros") +
      " on [0, π/5], marked in red at x ≈ " + roots.map(x => x.toFixed(5)).join(", ") + ".";
    plot.setAttribute("viewBox", "0 0 " + width + " " + height);
    plot.setAttribute("width", "100%");
    plot.setAttribute("height", height);
    plot.setAttribute("role", "img");
    plot.setAttribute("aria-label", title + ". " + desc);
    plot.replaceChildren(svg("title", {}, title), svg("desc", {}, desc), layer);
  }

  let previousN, previousWidth;
  function update() {
    const n = slider.valueAsNumber;
    const width = Math.round(plot.getBoundingClientRect().width);
    if (width <= 0 || (width === previousWidth && n === previousN)) return;
    const B = 5 * n;
    const roots = Array.from({ length: n }, (_, j) => zero(j, n, B));
    if (n !== previousN) {
      document.querySelectorAll("[data-n]").forEach(el => { el.textContent = n; });
      document.querySelectorAll("[data-b]").forEach(el => { el.textContent = B; });
      document.querySelectorAll("[data-roots]").forEach(el => {
        el.textContent = roots.map(x => x.toFixed(7)).join(", ");
      });
    }
    draw(n, B, roots, width);
    previousN = n;
    previousWidth = width;
  }

  slider.addEventListener("input", update);
  slider.addEventListener("change", update);
  if ("ResizeObserver" in window) new ResizeObserver(update).observe(plot);
  else window.addEventListener("resize", update);
  update();
})();
