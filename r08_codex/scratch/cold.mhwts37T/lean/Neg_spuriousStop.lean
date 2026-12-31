import Match
open Cut
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
example : verify net (.stop 0) (net 177) = true := by decide +kernel
