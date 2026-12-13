import FanRange
import FanTable3
import FanTable4
import FanTable5
import FanTable6
import FanTable7

namespace Fan

def decks : Tables
  | 3 => list3
  | 4 => list4
  | 5 => list5
  | 6 => list6
  | 7 => list7
  | _ => []

theorem assembled : ready decks := by
  intro d l u
  have : d=3 ∨ d=4 ∨ d=5 ∨ d=6 ∨ d=7 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl
  · exact cover3
  · exact cover4
  · exact cover5
  · exact cover6
  exact cover7

end Fan
