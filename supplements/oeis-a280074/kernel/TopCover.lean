import Top00
import Top01
import Top02
import Top03
import Top04
import Top05
import Top06
import Top07
import Top08
import Top09
import Top10
import Top11
import Top12
import Top13
import Top14
import Top15
import Top16
import Top17
import Top18
import Top19
import Top20
import Top21
import Top22
import Top23
import Top24
import Top25
import Top26
import Top27
import Top28
import Top29
import Top30
import Top31
import Top32
import Top33
import Top34
import Top35
import Top36
import Top37
import Top38
import Top39
import Top40
import Top41
import Top42
import Top43
import Top44
import Top45
import Top46

namespace PowerFour

def Covered (u v : Nat) : Prop :=
  ∀ p : Nat, u ≤ p → p < v → ∃ a b : Nat, 40001 ≤ a ∧ a ≤ p ∧ p < b ∧ interval a b = true

theorem of_interval {a b : Nat} (lo : 40001 ≤ a) (h : interval a b = true) : Covered a b :=
  fun _ x y => ⟨a,b,lo,x,y,h⟩

theorem cover_join {a b c : Nat} (h₁ : Covered a b) (h₂ : Covered b c) : Covered a c := by
  intro p x y
  rcases Nat.lt_or_ge p b with h|h
  · exact h₁ p x h
  · exact h₂ p h y

set_option maxHeartbeats 5000000 in
theorem cover : Covered 40001 127043 :=
  (@cover_join 40001 49417 127043 (@cover_join 40001 43633 49417 (@cover_join 40001 41627 43633 (@cover_join 40001 40813 41627 (@cover_join 40001 40387 40813 (@cover_join 40001 40169 40387 (@cover_join 40001 40099 40169 (of_interval (by decide : 40001 ≤ 40001) slice0)
    (of_interval (by decide : 40001 ≤ 40099) slice1))
    (@cover_join 40169 40253 40387 (of_interval (by decide : 40001 ≤ 40169) slice2)
    (of_interval (by decide : 40001 ≤ 40253) slice3)))
    (@cover_join 40387 40583 40813 (@cover_join 40387 40493 40583 (of_interval (by decide : 40001 ≤ 40387) slice4)
    (of_interval (by decide : 40001 ≤ 40493) slice5))
    (@cover_join 40583 40699 40813 (of_interval (by decide : 40001 ≤ 40583) slice6)
    (of_interval (by decide : 40001 ≤ 40699) slice7))))
    (@cover_join 40813 41177 41627 (@cover_join 40813 40973 41177 (@cover_join 40813 40879 40973 (of_interval (by decide : 40001 ≤ 40813) slice8)
    (of_interval (by decide : 40001 ≤ 40879) slice9))
    (@cover_join 40973 41077 41177 (of_interval (by decide : 40001 ≤ 40973) slice10)
    (of_interval (by decide : 40001 ≤ 41077) slice11)))
    (@cover_join 41177 41341 41627 (@cover_join 41177 41231 41341 (of_interval (by decide : 40001 ≤ 41177) slice12)
    (of_interval (by decide : 40001 ≤ 41231) slice13))
    (@cover_join 41341 41443 41627 (of_interval (by decide : 40001 ≤ 41341) slice14)
    (@cover_join 41443 41543 41627 (of_interval (by decide : 40001 ≤ 41443) slice15)
    (of_interval (by decide : 40001 ≤ 41543) slice16))))))
    (@cover_join 41627 42491 43633 (@cover_join 41627 42019 42491 (@cover_join 41627 41851 42019 (@cover_join 41627 41737 41851 (of_interval (by decide : 40001 ≤ 41627) slice17)
    (of_interval (by decide : 40001 ≤ 41737) slice18))
    (@cover_join 41851 41947 42019 (of_interval (by decide : 40001 ≤ 41851) slice19)
    (of_interval (by decide : 40001 ≤ 41947) slice20)))
    (@cover_join 42019 42223 42491 (@cover_join 42019 42139 42223 (of_interval (by decide : 40001 ≤ 42019) slice21)
    (of_interval (by decide : 40001 ≤ 42139) slice22))
    (@cover_join 42223 42331 42491 (of_interval (by decide : 40001 ≤ 42223) slice23)
    (@cover_join 42331 42409 42491 (of_interval (by decide : 40001 ≤ 42331) slice24)
    (of_interval (by decide : 40001 ≤ 42409) slice25)))))
    (@cover_join 42491 42953 43633 (@cover_join 42491 42727 42953 (@cover_join 42491 42643 42727 (of_interval (by decide : 40001 ≤ 42491) slice26)
    (of_interval (by decide : 40001 ≤ 42643) slice27))
    (@cover_join 42727 42839 42953 (of_interval (by decide : 40001 ≤ 42727) slice28)
    (of_interval (by decide : 40001 ≤ 42839) slice29)))
    (@cover_join 42953 43207 43633 (@cover_join 42953 43063 43207 (of_interval (by decide : 40001 ≤ 42953) slice30)
    (of_interval (by decide : 40001 ≤ 43063) slice31))
    (@cover_join 43207 43391 43633 (of_interval (by decide : 40001 ≤ 43207) slice32)
    (@cover_join 43391 43517 43633 (of_interval (by decide : 40001 ≤ 43391) slice33)
    (of_interval (by decide : 40001 ≤ 43517) slice34)))))))
    (@cover_join 43633 46099 49417 (@cover_join 43633 44699 46099 (@cover_join 43633 44131 44699 (@cover_join 43633 43943 44131 (@cover_join 43633 43781 43943 (of_interval (by decide : 40001 ≤ 43633) slice35)
    (of_interval (by decide : 40001 ≤ 43781) slice36))
    (@cover_join 43943 44029 44131 (of_interval (by decide : 40001 ≤ 43943) slice37)
    (of_interval (by decide : 40001 ≤ 44029) slice38)))
    (@cover_join 44131 44449 44699 (@cover_join 44131 44267 44449 (of_interval (by decide : 40001 ≤ 44131) slice39)
    (of_interval (by decide : 40001 ≤ 44267) slice40))
    (@cover_join 44449 44563 44699 (of_interval (by decide : 40001 ≤ 44449) slice41)
    (of_interval (by decide : 40001 ≤ 44563) slice42))))
    (@cover_join 44699 45293 46099 (@cover_join 44699 44963 45293 (@cover_join 44699 44839 44963 (of_interval (by decide : 40001 ≤ 44699) slice43)
    (of_interval (by decide : 40001 ≤ 44839) slice44))
    (@cover_join 44963 45131 45293 (of_interval (by decide : 40001 ≤ 44963) slice45)
    (of_interval (by decide : 40001 ≤ 45131) slice46)))
    (@cover_join 45293 45599 46099 (@cover_join 45293 45433 45599 (of_interval (by decide : 40001 ≤ 45293) slice47)
    (of_interval (by decide : 40001 ≤ 45433) slice48))
    (@cover_join 45599 45763 46099 (of_interval (by decide : 40001 ≤ 45599) slice49)
    (@cover_join 45763 45943 46099 (of_interval (by decide : 40001 ≤ 45763) slice50)
    (of_interval (by decide : 40001 ≤ 45943) slice51))))))
    (@cover_join 46099 47657 49417 (@cover_join 46099 46751 47657 (@cover_join 46099 46447 46751 (@cover_join 46099 46271 46447 (of_interval (by decide : 40001 ≤ 46099) slice52)
    (of_interval (by decide : 40001 ≤ 46271) slice53))
    (@cover_join 46447 46591 46751 (of_interval (by decide : 40001 ≤ 46447) slice54)
    (of_interval (by decide : 40001 ≤ 46591) slice55)))
    (@cover_join 46751 47137 47657 (@cover_join 46751 46919 47137 (of_interval (by decide : 40001 ≤ 46751) slice56)
    (of_interval (by decide : 40001 ≤ 46919) slice57))
    (@cover_join 47137 47309 47657 (of_interval (by decide : 40001 ≤ 47137) slice58)
    (@cover_join 47309 47501 47657 (of_interval (by decide : 40001 ≤ 47309) slice59)
    (of_interval (by decide : 40001 ≤ 47501) slice60)))))
    (@cover_join 47657 48449 49417 (@cover_join 47657 48017 48449 (@cover_join 47657 47819 48017 (of_interval (by decide : 40001 ≤ 47657) slice61)
    (of_interval (by decide : 40001 ≤ 47819) slice62))
    (@cover_join 48017 48239 48449 (of_interval (by decide : 40001 ≤ 48017) slice63)
    (of_interval (by decide : 40001 ≤ 48239) slice64)))
    (@cover_join 48449 48817 49417 (@cover_join 48449 48619 48817 (of_interval (by decide : 40001 ≤ 48449) slice65)
    (of_interval (by decide : 40001 ≤ 48619) slice66))
    (@cover_join 48817 49031 49417 (of_interval (by decide : 40001 ≤ 48817) slice67)
    (@cover_join 49031 49201 49417 (of_interval (by decide : 40001 ≤ 49031) slice68)
    (of_interval (by decide : 40001 ≤ 49201) slice69))))))))
    (@cover_join 49417 60589 127043 (@cover_join 49417 53699 60589 (@cover_join 49417 51287 53699 (@cover_join 49417 50273 51287 (@cover_join 49417 49831 50273 (@cover_join 49417 49633 49831 (of_interval (by decide : 40001 ≤ 49417) slice70)
    (of_interval (by decide : 40001 ≤ 49633) slice71))
    (@cover_join 49831 50053 50273 (of_interval (by decide : 40001 ≤ 49831) slice72)
    (of_interval (by decide : 40001 ≤ 50053) slice73)))
    (@cover_join 50273 50777 51287 (@cover_join 50273 50513 50777 (of_interval (by decide : 40001 ≤ 50273) slice74)
    (of_interval (by decide : 40001 ≤ 50513) slice75))
    (@cover_join 50777 51043 51287 (of_interval (by decide : 40001 ≤ 50777) slice76)
    (of_interval (by decide : 40001 ≤ 51043) slice77))))
    (@cover_join 51287 52253 53699 (@cover_join 51287 51721 52253 (@cover_join 51287 51503 51721 (of_interval (by decide : 40001 ≤ 51287) slice78)
    (of_interval (by decide : 40001 ≤ 51503) slice79))
    (@cover_join 51721 51977 52253 (of_interval (by decide : 40001 ≤ 51721) slice80)
    (of_interval (by decide : 40001 ≤ 51977) slice81)))
    (@cover_join 52253 52859 53699 (@cover_join 52253 52561 52859 (of_interval (by decide : 40001 ≤ 52253) slice82)
    (of_interval (by decide : 40001 ≤ 52561) slice83))
    (@cover_join 52859 53113 53699 (of_interval (by decide : 40001 ≤ 52859) slice84)
    (@cover_join 53113 53407 53699 (of_interval (by decide : 40001 ≤ 53113) slice85)
    (of_interval (by decide : 40001 ≤ 53407) slice86))))))
    (@cover_join 53699 56731 60589 (@cover_join 53699 54979 56731 (@cover_join 53699 54367 54979 (@cover_join 53699 54001 54367 (of_interval (by decide : 40001 ≤ 53699) slice87)
    (of_interval (by decide : 40001 ≤ 54001) slice88))
    (@cover_join 54367 54623 54979 (of_interval (by decide : 40001 ≤ 54367) slice89)
    (of_interval (by decide : 40001 ≤ 54623) slice90)))
    (@cover_join 54979 55691 56731 (@cover_join 54979 55337 55691 (of_interval (by decide : 40001 ≤ 54979) slice91)
    (of_interval (by decide : 40001 ≤ 55337) slice92))
    (@cover_join 55691 56009 56731 (of_interval (by decide : 40001 ≤ 55691) slice93)
    (@cover_join 56009 56401 56731 (of_interval (by decide : 40001 ≤ 56009) slice94)
    (of_interval (by decide : 40001 ≤ 56401) slice95)))))
    (@cover_join 56731 58229 60589 (@cover_join 56731 57427 58229 (@cover_join 56731 57073 57427 (of_interval (by decide : 40001 ≤ 56731) slice96)
    (of_interval (by decide : 40001 ≤ 57073) slice97))
    (@cover_join 57427 57839 58229 (of_interval (by decide : 40001 ≤ 57427) slice98)
    (of_interval (by decide : 40001 ≤ 57839) slice99)))
    (@cover_join 58229 59113 60589 (@cover_join 58229 58687 59113 (of_interval (by decide : 40001 ≤ 58229) slice100)
    (of_interval (by decide : 40001 ≤ 58687) slice101))
    (@cover_join 59113 59513 60589 (of_interval (by decide : 40001 ≤ 59113) slice102)
    (@cover_join 59513 60037 60589 (of_interval (by decide : 40001 ≤ 59513) slice103)
    (of_interval (by decide : 40001 ≤ 60037) slice104)))))))
    (@cover_join 60589 73943 127043 (@cover_join 60589 65899 73943 (@cover_join 60589 62743 65899 (@cover_join 60589 61613 62743 (@cover_join 60589 61051 61613 (of_interval (by decide : 40001 ≤ 60589) slice105)
    (of_interval (by decide : 40001 ≤ 61051) slice106))
    (@cover_join 61613 62137 62743 (of_interval (by decide : 40001 ≤ 61613) slice107)
    (of_interval (by decide : 40001 ≤ 62137) slice108)))
    (@cover_join 62743 63857 65899 (@cover_join 62743 63367 63857 (of_interval (by decide : 40001 ≤ 62743) slice109)
    (of_interval (by decide : 40001 ≤ 63367) slice110))
    (@cover_join 63857 64613 65899 (of_interval (by decide : 40001 ≤ 63857) slice111)
    (@cover_join 64613 65269 65899 (of_interval (by decide : 40001 ≤ 64613) slice112)
    (of_interval (by decide : 40001 ≤ 65269) slice113)))))
    (@cover_join 65899 69061 73943 (@cover_join 65899 67421 69061 (@cover_join 65899 66697 67421 (of_interval (by decide : 40001 ≤ 65899) slice114)
    (of_interval (by decide : 40001 ≤ 66697) slice115))
    (@cover_join 67421 68147 69061 (of_interval (by decide : 40001 ≤ 67421) slice116)
    (of_interval (by decide : 40001 ≤ 68147) slice117)))
    (@cover_join 69061 70901 73943 (@cover_join 69061 70009 70901 (of_interval (by decide : 40001 ≤ 69061) slice118)
    (of_interval (by decide : 40001 ≤ 70009) slice119))
    (@cover_join 70901 71821 73943 (of_interval (by decide : 40001 ≤ 70901) slice120)
    (@cover_join 71821 72823 73943 (of_interval (by decide : 40001 ≤ 71821) slice121)
    (of_interval (by decide : 40001 ≤ 72823) slice122))))))
    (@cover_join 73943 88337 127043 (@cover_join 73943 79151 88337 (@cover_join 73943 76367 79151 (@cover_join 73943 75109 76367 (of_interval (by decide : 40001 ≤ 73943) slice123)
    (of_interval (by decide : 40001 ≤ 75109) slice124))
    (@cover_join 76367 77659 79151 (of_interval (by decide : 40001 ≤ 76367) slice125)
    (of_interval (by decide : 40001 ≤ 77659) slice126)))
    (@cover_join 79151 82189 88337 (@cover_join 79151 80657 82189 (of_interval (by decide : 40001 ≤ 79151) slice127)
    (of_interval (by decide : 40001 ≤ 80657) slice128))
    (@cover_join 82189 84059 88337 (of_interval (by decide : 40001 ≤ 82189) slice129)
    (@cover_join 84059 86117 88337 (of_interval (by decide : 40001 ≤ 84059) slice130)
    (of_interval (by decide : 40001 ≤ 86117) slice131)))))
    (@cover_join 88337 100271 127043 (@cover_join 88337 93523 100271 (@cover_join 88337 90793 93523 (of_interval (by decide : 40001 ≤ 88337) slice132)
    (of_interval (by decide : 40001 ≤ 90793) slice133))
    (@cover_join 93523 96643 100271 (of_interval (by decide : 40001 ≤ 93523) slice134)
    (of_interval (by decide : 40001 ≤ 96643) slice135)))
    (@cover_join 100271 109583 127043 (@cover_join 100271 104479 109583 (of_interval (by decide : 40001 ≤ 100271) slice136)
    (of_interval (by decide : 40001 ≤ 104479) slice137))
    (@cover_join 109583 115981 127043 (of_interval (by decide : 40001 ≤ 109583) slice138)
    (@cover_join 115981 124277 127043 (of_interval (by decide : 40001 ≤ 115981) slice139)
    (of_interval (by decide : 40001 ≤ 124277) slice140)))))))))

end PowerFour
