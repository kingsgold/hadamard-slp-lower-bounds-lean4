import Match
open Cut
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
example : neg 0 1 = false := by decide +kernel
