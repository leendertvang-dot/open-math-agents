import OMAStatements.S_mo_496324
open OMA.S_mo_496324

theorem OMA.solution : type_of% @OMA.S_mo_496324.main := by
  intro T A B U V Y X p q i z a s l d b r k
  have h x : X.H (q x) = q (Y.H x) := X.project _ _ (by rw [← l, Y.harm, z]) ⟨q (Y.G x), by rw [← l, Y.split, s]⟩
  have g x : q (Y.G x) = X.G (q x) := X.uniqueG _ _ (by rw [← l, Y.split, s, X.split, h]) (by rw [h, Y.normG, z]) (X.normG _)
  have t t : X.sol t = p (Y.sol t) := X.unique _ _ (k _ (Y.inBall t)) (by rw [← b, ← g, ← d, ← r, ← a, ← Y.fix])
  have u s t : quad X s t = q (quad Y s t) := by simp only [quad, ← r, ← b, h]
  have v s : kur X s = q (kur Y s) := by simp only [kur, t, ← b, h]
  have w x : q x = X.zero ↔ x = Y.zero := z ▸ ⟨i _ _, congrArg q⟩
  simp [u, v, w]
