/*
 * Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 * Authors: Christian Reitwiessner
 */

const packed = document.getElementById("docgen-packed-main");

if (packed) {
  const status = packed.querySelector('[role="status"]');
  status.textContent = "Loading declarations…";
  try {
    const compressed = Uint8Array.from(atob(packed.querySelector("script").textContent), c => c.charCodeAt(0));
    const stream = new Blob([compressed]).stream().pipeThrough(new DecompressionStream("gzip"));
    // The publishing workflow encodes this same-origin HTML after building the API pages.
    const declarations = document.createElement("template");
    declarations.innerHTML = await new Response(stream).text();
    packed.replaceWith(declarations.content);

    // The browser may have tried to resolve the fragment before its declaration was inserted.
    const fragment = location.hash.slice(1);
    let id = fragment;
    try {
      id = decodeURIComponent(fragment);
    } catch {
      // A literal percent in an anchor need not form a URL escape.
    }
    if (id) document.getElementById(id)?.scrollIntoView();
  } catch (error) {
    status.textContent = "Could not load declarations. The Lean source is linked in the sidebar.";
    console.error(error);
  }
}
