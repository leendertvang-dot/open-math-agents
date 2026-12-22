import OMAStatements.S_mo_472522
open OMA.S_mo_472522 Set Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_472522.main := by
  intro X _ _ o Y h f A B s
  have t (y : Y) : Tendsto (o · y) (𝓝[≠] 0) (𝓝 y.1) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun t i => (f y y.2 t i).symm)
  have m (C : Set Y) (a : Y) : a.1 ∈ plus o (Subtype.val '' C) ↔ a ∈ C :=
    ⟨fun ⟨_, ⟨b, c, rfl⟩, d⟩ => by rwa [Subtype.ext (tendsto_nhds_unique (t a) d)], fun h => ⟨a, ⟨a, h, rfl⟩, t a⟩⟩
  have k : s ↔ A ∪ B = univ ∧ Disjoint A B := by
    refine ⟨fun ⟨a, b⟩ => ⟨eq_univ_of_forall fun y => (a.le ⟨y, y.2, t y⟩).imp (m A y).1 (m B y).1, disjoint_left.2 fun y c d => disjoint_left.1 b ((m A y).2 c) ((m B y).2 d)⟩, fun ⟨a, b⟩ => ⟨ext fun x => ⟨fun ⟨y, c, d⟩ => (a.ge trivial : (⟨y, c⟩ : Y) ∈ A ∪ B).imp (fun h => ⟨y, ⟨⟨y, c⟩, h, rfl⟩, d⟩) fun h => ⟨y, ⟨⟨y, c⟩, h, rfl⟩, d⟩, ?_⟩, disjoint_left.2 ?_⟩⟩
    · rintro (⟨_, ⟨y, _, rfl⟩, d⟩ | ⟨_, ⟨y, _, rfl⟩, d⟩) <;> exact ⟨y, y.2, d⟩
    · rintro x ⟨_, ⟨y, c, rfl⟩, d⟩ ⟨_, ⟨z, e, rfl⟩, f⟩
      exact disjoint_left.1 b c (Subtype.ext (tendsto_nhds_unique d f) ▸ e)
  refine ⟨k, fun p q a b e => ?_⟩
  have ⟨u, v⟩ := k.1 e
  have ⟨x, _, c, d⟩ := isPreconnected_closed_iff.1 (isConnected_iff_connectedSpace.1 h).isPreconnected_univ A B p q u.ge (by simpa) (by simpa)
  exact disjoint_left.1 v c d
