import OMAStatements.S_oeis_a307087

/-!
Research draft, not kernel-checked. Two exact infinite families of diagonal
returns for A307087. The first two families found by our search were already
in upstream PR #219409 and are intentionally not repeated here.
These two further families were not present in the retrieved patch of that PR.
Other concurrent work and the live desk still need to be checked.
-/

namespace WorkHandoff.Abmod
open OMA.S_oeis_a307087

private theorem transition {a b q r : ℕ}
    (eq : b*a = r+(b+a+1)*q) (lt : r < b+a+1) :
    step (a,b) = (b,r) := by
  change (_, (b*a)%(b+a+1)) = _
  rw [eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt lt]

theorem return300 (t : ℕ) :
    step^[5] (300*t+202,300*t+202) = (288*t+196,288*t+196) := by
  have h1 : step (300*t+202,300*t+202) = (300*t+202,450*t+304) :=
    transition (q := 150*t+100) (by ring) (by omega)
  have h2 : step (300*t+202,450*t+304) = (450*t+304,90*t+61) :=
    transition (q := 180*t+121) (by ring) (by omega)
  have h3 : step (450*t+304,90*t+61) = (90*t+61,360*t+244) :=
    transition (q := 75*t+50) (by ring) (by omega)
  have h4 : step (90*t+61,360*t+244) = (360*t+244,288*t+196) :=
    transition (q := 72*t+48) (by ring) (by omega)
  have h5 : step (360*t+244,288*t+196) = (288*t+196,288*t+196) :=
    transition (q := 160*t+108) (by ring) (by omega)
  change step (step (step (step (step (300*t+202,300*t+202))))) = _
  rw [h1,h2,h3,h4,h5]

theorem return550 (t : ℕ) :
    step^[4] (550*t+408,550*t+408) = (360*t+268,360*t+268) := by
  have h1 : step (550*t+408,550*t+408) = (550*t+408,825*t+613) :=
    transition (q := 275*t+203) (by ring) (by omega)
  have h2 : step (550*t+408,825*t+613) = (825*t+613,990*t+736) :=
    transition (q := 330*t+244) (by ring) (by omega)
  have h3 : step (825*t+613,990*t+736) = (990*t+736,360*t+268) :=
    transition (q := 450*t+334) (by ring) (by omega)
  have h4 : step (990*t+736,360*t+268) = (360*t+268,360*t+268) :=
    transition (q := 264*t+196) (by ring) (by omega)
  change step (step (step (step (550*t+408,550*t+408)))) = _
  rw [h1,h2,h3,h4]

theorem smaller300 (t : ℕ) : 288*t+196 < 300*t+202 := by omega
theorem smaller550 (t : ℕ) : 360*t+268 < 550*t+408 := by omega

end WorkHandoff.Abmod
