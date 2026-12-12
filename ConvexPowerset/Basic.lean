/-
Copyright (c) 2026 Noam Zilberstein. All rights reserved.
Authors: Noam Zilberstein
-/
import ConvexPowerset.Distr.Powerdomain
import ConvexPowerset.Distr.Topology

universe u

@[ext]
structure ConvexPowerset (α : Type u) where
  set : Set (Distr α)
  nonempty : set.Nonempty
  convex : Convex ENNReal (Subtype.val '' set)
  closed : IsClosed set
  upcl : IsUpperSet set

instance {α : Type u} : Membership (Distr α) (ConvexPowerset α) where
  mem s d := d ∈ s.set

lemma hassum_1_convex {α : Type u} : Convex ENNReal { d : WithBot α → ENNReal | HasSum d 1} := by
  refine convex_iff_forall_pos.mpr ?_; simp only [Set.mem_setOf_eq]
  intro d hd d' hd' p q hp hq hpq
  have heq (r : ENNReal) (e : WithBot α → ENNReal) : r • e = fun x => r • e x := rfl
  have hr (r : ENNReal) : r = r • 1 := by simp
  rw [← hpq, heq p d, heq q d']; refine HasSum.add ?_ ?_
  · nth_rewrite 2 [hr p]; refine (Summable.hasSum_iff ENNReal.summable).mpr ?_
    rw [ENNReal.tsum_const_smul p, HasSum.tsum_eq hd]
  · nth_rewrite 2 [hr q]; refine (Summable.hasSum_iff ENNReal.summable).mpr ?_
    rw [ENNReal.tsum_const_smul q, HasSum.tsum_eq hd']

instance {α : Type u} : Bot (ConvexPowerset α) where
  bot := {
    set := Set.univ
    nonempty := Set.univ_nonempty
    convex := by
      convert hassum_1_convex using 1; ext d; constructor
      · rintro ⟨μ, _, rfl⟩; exact μ.2
      · intro hs; exact ⟨⟨d, hs⟩, Set.mem_univ _, rfl⟩
    closed := isClosed_univ
    upcl _ _ _ _ := Set.mem_univ _
}

def with_bot {α β : Type u} [Bot β] (f : α → β) (x : WithBot α) : β :=
  match x with
  | ⊥ => ⊥
  | WithBot.some y => f y
