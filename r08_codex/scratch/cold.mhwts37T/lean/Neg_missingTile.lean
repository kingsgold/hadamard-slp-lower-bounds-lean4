import Match
open Cut
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
example : checkIDs (witness.drop 1) = true := by decide +kernel
