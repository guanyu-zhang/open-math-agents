import Grid00
import Grid01
import Grid02
import Grid03
import Grid04
import Grid05
import Grid06
import Grid07
import Grid08
import Grid09
import Grid10
import Grid11
import Grid12
import Grid13
import Grid14
import Grid15
import Grid16
import Grid17
import Grid18
import Grid19
import Grid20
import Grid21
import Grid22
import Grid23
import Grid24
import Grid25
import Grid26
import Grid27
import Grid28
import Grid29
import Grid30
import Grid31
import Grid32
import Grid33
import Grid34
import Grid35
import Grid36
import Grid37
import Grid38
import Grid39
import Grid40
import Grid41
import Grid42
import Grid43
import Grid44

namespace PowerFive

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem partitionlow : low = Grid00.part ++ Grid01.part ++ Grid02.part ++ Grid03.part ++ Grid04.part ++ Grid05.part ++ Grid06.part ++ Grid07.part ++ Grid08.part ++ Grid09.part ++ Grid10.part ++ Grid11.part ++ Grid12.part ++ Grid13.part ++ Grid14.part ++ Grid15.part ++ Grid16.part ++ Grid17.part ++ Grid18.part ++ Grid19.part ++ Grid20.part ++ Grid21.part ++ Grid22.part ++ Grid23.part ++ Grid24.part ++ Grid25.part ++ Grid26.part ++ Grid27.part ++ Grid28.part ++ Grid29.part ++ Grid30.part ++ Grid31.part ++ Grid32.part ++ Grid33.part ++ Grid34.part ++ Grid35.part ++ Grid36.part ++ Grid37.part ++ Grid38.part := by decide +kernel

set_option maxHeartbeats 3000000 in
theorem checklow : low.all row = true := by
  rw [partitionlow]
  simp only [List.all_append, Grid00.checked, Grid01.checked, Grid02.checked, Grid03.checked, Grid04.checked, Grid05.checked, Grid06.checked, Grid07.checked, Grid08.checked, Grid09.checked, Grid10.checked, Grid11.checked, Grid12.checked, Grid13.checked, Grid14.checked, Grid15.checked, Grid16.checked, Grid17.checked, Grid18.checked, Grid19.checked, Grid20.checked, Grid21.checked, Grid22.checked, Grid23.checked, Grid24.checked, Grid25.checked, Grid26.checked, Grid27.checked, Grid28.checked, Grid29.checked, Grid30.checked, Grid31.checked, Grid32.checked, Grid33.checked, Grid34.checked, Grid35.checked, Grid36.checked, Grid37.checked, Grid38.checked, Bool.and_self]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem partitionhigh : high = Grid39.part ++ Grid40.part ++ Grid41.part ++ Grid42.part ++ Grid43.part ++ Grid44.part := by decide +kernel

set_option maxHeartbeats 3000000 in
theorem checkhigh : high.all giant = true := by
  rw [partitionhigh]
  simp only [List.all_append, Grid39.checked, Grid40.checked, Grid41.checked, Grid42.checked, Grid43.checked, Grid44.checked, Bool.and_self]

end PowerFive
