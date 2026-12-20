const omittedLibraryKeys = new Set(LIBRARY_ALIASES);

// Show the linked result even when its chapter and proof notes are collapsed.
function revealEntry(hash) {
  if (!hash) return;
  let id;
  try { id = decodeURIComponent(hash.slice(1)); } catch { return; }
  let target = document.getElementById(id);
  if (!target && /^(?:(?:details-)?foundation-[a-z][\w-]*|result-[a-z]\w*)$/.test(id)) {
    const key = id.replace(/^(?:(?:details-)?foundation-|result-)/, "").replaceAll("-", "_");
    const section = key === "main_statement" ? "paper-result-1-1" :
      omittedLibraryKeys.has(key) ? "paper-section-foundations" : "paper-section-cohomological-induction";
    target = document.getElementById(section);
    history.replaceState(null, "", "#" + target.id);
  }
  if (!target) return;
  const row = target.closest("[data-entry-key]");
  if (!row) {
    if (target.tagName === "DETAILS") {
      target.open = true;
      target.scrollIntoView({block: "start"});
    }
    return;
  }
  for (let parent = target; parent; parent = parent.parentElement) {
    if (parent.tagName === "DETAILS") parent.open = true;
  }
  row.querySelector(".result-notes").open = true;
  row.scrollIntoView({block: "start"});
}

window.addEventListener("hashchange", () => revealEntry(location.hash));
window.addEventListener("pageshow", () => revealEntry(location.hash));
document.addEventListener("click", event => {
  if (event.defaultPrevented || event.ctrlKey || event.metaKey || event.shiftKey || event.altKey) return;
  const a = event.target.closest("a");
  if (!a) return;
  const href = a.getAttribute("href") || a.getAttributeNS("http://www.w3.org/1999/xlink", "href");
  if (href && href.startsWith("#") && href === location.hash) {
    requestAnimationFrame(() => revealEntry(href));
  }
});
