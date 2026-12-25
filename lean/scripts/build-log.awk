# Bounded build log (adapted from the local-counting formalization): saves at most 512 KiB of Lake output,
# prints at most 2000 diagnostic lines to the console (counts continue), hides per-module "Built" lines,
# and counts warnings by kind. Lean 4.36 prints "declaration uses `sorry`" (backticks).
BEGIN { limit = 524288; shown = 0; maxshown = 2000; other = 0; sorry = 0; advisory = 0 }
function show(line) { if (shown < maxshown) print line; else if (shown == maxshown) print "Console output capped at " maxshown " lines; counts continue."; shown++ }
{
  if (!capped) {
    bytes += length($0) + 1
    if (bytes <= limit) print > logfile
    else { capped = 1; show("Saved log reached 512 KiB; further output appears on the console only (capped).") }
  }
}
/^warning: .*imports .* from package .*designed for use with the module system/ { advisory++; next }
/declaration uses .sorry./ { sorry++; show($0); next }
/^warning: / { other++; show($0); next }
/^(⚠|✔|ℹ) \[[0-9]+\/[0-9]+\] (Built|Replayed) / { if (/^⚠/) show($0); next }
{ show($0) }
END {
  printf "Lake warning summary: %d sorry, %d other, %d module advisories (saved log %s)\n", sorry, other, advisory, logfile
  printf "%d %d %d\n", sorry, other, advisory > countfile
}
