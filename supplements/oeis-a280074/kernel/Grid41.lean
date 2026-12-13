import FiveSearch

namespace PowerFive.Grid41

def chunk0 : List Nat := [7703,7717,7723,7727,7741,7753,7757,7759,7789,7793,7817,7823,7829,7841,7853,7867,7873,7877,7879,7883,7901,7907,7919,7927,7933,7937,7949,7951,7963,7993]
def chunk1 : List Nat := [8009,8011,8017,8039,8053,8059,8069,8081,8087,8089,8093,8101,8111,8117,8123,8147,8161,8167,8171,8179,8191,8209,8219,8221,8231,8233,8237,8243,8263,8269]
def chunk2 : List Nat := [8273,8287,8291,8293,8297,8311,8317,8329,8353,8363,8369,8377,8387,8389,8419,8423,8429,8431,8443,8447,8461,8467,8501,8513,8521,8527,8537,8539,8543,8563]
def chunk3 : List Nat := [8573,8581,8597,8599,8609,8623,8627,8629,8641,8647,8663,8669,8677,8681,8689,8693,8699,8707,8713,8719,8731,8737,8741,8747,8753,8761,8779,8783,8803,8807]
def chunk4 : List Nat := [8819,8821,8831,8837,8839,8849,8861,8863,8867,8887,8893,8923,8929,8933,8941,8951,8963,8969,8971,8999,9001,9007,9011,9013,9029,9041,9043,9049,9059,9067]
def chunk5 : List Nat := [9091,9103,9109,9127,9133,9137,9151,9157,9161,9173,9181,9187,9199,9203,9209,9221,9227,9239,9241,9257,9277,9281,9283,9293,9311,9319,9323,9337,9341,9343]
def chunk6 : List Nat := [9349,9371,9377,9391,9397,9403,9413,9419,9421,9431,9433,9437,9439,9461]

def part : List Nat := chunk0 ++ chunk1 ++ chunk2 ++ chunk3 ++ chunk4 ++ chunk5 ++ chunk6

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

theorem checked : part.all giant = true := by
  simp only [part, List.all_append, c0, c1, c2, c3, c4, c5, c6, Bool.and_self]

end PowerFive.Grid41
