import Match
open Cut
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
example : loss net witness = 1 := by decide +kernel
