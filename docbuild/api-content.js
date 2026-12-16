/*
 * Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 * Authors: Christian Reitwiessner
 */

const packed = document.getElementById("docgen-packed-main");
const SCROLL_KEY = "docgenScrollY";

/** Whether the browser is returning to this page rather than following a link to it. */
function isReturnVisit() {
  const type = performance.getEntriesByType("navigation")[0]?.type;
  return type === "reload" || type === "back_forward";
}

if (packed) {
  // The page is too short for the browser to restore its position before the declarations
  // arrive, so remember the position and restore it below. A reload can ignore history changes
  // made while the page unloads, so also record the position once the reader stops scrolling.
  const remember = () => {
    history.replaceState({ ...history.state, [SCROLL_KEY]: scrollY }, "");
  };
  let timer;
  addEventListener("scroll", () => {
    clearTimeout(timer);
    timer = setTimeout(remember, 200);
  }, { passive: true });
  addEventListener("pagehide", remember);

  const status = packed.querySelector('[role="status"]');
  status.textContent = "Loading declarations…";
  try {
    const encoded = packed.querySelector("script").textContent;
    // Fetching a data URL decodes the base64 natively, which is much faster than `atob`.
    const response = await fetch(`data:application/gzip;base64,${encoded}`);
    const stream = response.body.pipeThrough(new DecompressionStream("gzip"));
    // The publishing workflow encodes this same-origin HTML after building the API pages.
    const declarations = document.createElement("template");
    declarations.innerHTML = await new Response(stream).text();
    packed.replaceWith(declarations.content);

    const saved = history.state?.[SCROLL_KEY];
    if (isReturnVisit()) {
      // Without a recorded position, leave the restoration to the browser.
      if (typeof saved === "number") scrollTo(0, saved);
    } else {
      // The browser may have tried to resolve the fragment before its declaration was inserted.
      const fragment = location.hash.slice(1);
      let id = fragment;
      try {
        id = decodeURIComponent(fragment);
      } catch {
        // A literal percent in an anchor need not form a URL escape.
      }
      if (id) document.getElementById(id)?.scrollIntoView();
    }
  } catch (error) {
    status.textContent = "Could not load declarations. The Lean source is linked in the sidebar.";
    console.error(error);
  }
}
