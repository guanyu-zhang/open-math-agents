import FiveSearch

namespace PowerFive.Grid40

def chunk0 : List Nat := [6689,6691,6701,6703,6709,6719,6733,6737,6761,6763,6779,6781,6791,6793,6803,6823]
def chunk1 : List Nat := [6827,6829,6833,6841,6857,6863,6869,6871,6883,6899,6907,6911,6917,6947,6949,6959]
def chunk2 : List Nat := [6961,6967,6971,6977,6983,6991,6997,7001,7013,7019,7027,7039,7043,7057,7069,7079]
def chunk3 : List Nat := [7103,7109,7121,7127,7129,7151,7159,7177,7187,7193,7207,7211,7213,7219,7229,7237]
def chunk4 : List Nat := [7243,7247,7253,7283,7297,7307,7309,7321,7331,7333,7349,7351,7369,7393,7411,7417]
def chunk5 : List Nat := [7433,7451,7457,7459,7477,7481,7487,7489,7499,7507,7517,7523,7529,7537,7541,7547]
def chunk6 : List Nat := [7549,7559,7561,7573,7577,7583,7589,7591,7603,7607,7621,7639,7643,7649,7669,7673]
def chunk7 : List Nat := [7681,7687,7691,7699]

def part : List Nat := chunk0 ++ chunk1 ++ chunk2 ++ chunk3 ++ chunk4 ++ chunk5 ++ chunk6 ++ chunk7

set_option maxHeartbeats 60000000 in
theorem c0 : chunk0.all giant = true := by decide +kernel
set_option maxHeartbeats 60000000 in
theorem c1 : chunk1.all giant = true := by decide +kernel
set_option maxHeartbeats 60000000 in
theorem c2 : chunk2.all giant = true := by decide +kernel
set_option maxHeartbeats 60000000 in
theorem c3 : chunk3.all giant = true := by decide +kernel
set_option maxHeartbeats 60000000 in
theorem c4 : chunk4.all giant = true := by decide +kernel
set_option maxHeartbeats 60000000 in
theorem c5 : chunk5.all giant = true := by decide +kernel
set_option maxHeartbeats 60000000 in
theorem c6 : chunk6.all giant = true := by decide +kernel
set_option maxHeartbeats 60000000 in
theorem c7 : chunk7.all giant = true := by decide +kernel

theorem checked : part.all giant = true := by
  simp only [part, List.all_append, c0, c1, c2, c3, c4, c5, c6, c7, Bool.and_self]

end PowerFive.Grid40
