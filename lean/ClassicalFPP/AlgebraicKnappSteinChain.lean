import ClassicalFPP.AlgebraicKnappStein
import Mathlib.CategoryTheory.ComposableArrows.Basic

/-! Composition of regular operators along one ordered list of parabolics. -/

noncomputable section
open CategoryTheory

namespace ClassicalFPP.AlgebraicKnappSteinFamily

universe u
variable {A g Λ : Type*} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates A g} [P.Presentation] {n : ℕ}

local notation "I" => Fin (n + 1)

variable (Y : Λ → Option (Fin (n + 1)) → Representations.{u} P)
    (B : ∀ v, Y v none ⟶ Y v (some 0))
    (C : ∀ v, ∀ i : Fin n, Y v (some i.castSucc) ⟶ Y v (some i.succ))

/-- The position before the first wall precedes all the remaining positions. -/
def Forward : Option (Fin (n + 1)) → Option (Fin (n + 1)) → Prop
  | none, _ => True
  | some _, none => False
  | some i, some j => i ≤ j

theorem Forward.trans {i j k : Option (Fin (n + 1))} (h : Forward i j) (h' : Forward j k) :
    Forward i k := by
  cases i <;> cases j <;> cases k <;> simp only [Forward] at * <;> first | trivial | exact le_trans h h'

/-- The ordered product between two intermediate parabolics. -/
def wallProduct (v : Λ) (i j : I) (h : i ≤ j) : Y v (some i) ⟶ Y v (some j) :=
  (ComposableArrows.mkOfObjOfMapSucc (fun k ↦ Y v (some k)) (C v)).map (homOfLE h)

@[simp] theorem wallProduct_same (v : Λ) (i : I) : wallProduct Y C v i i le_rfl = 𝟙 _ :=
  (ComposableArrows.mkOfObjOfMapSucc (fun k ↦ Y v (some k)) (C v)).map_id i

theorem wallProduct_add (v : Λ) (i j k : I) (h : i ≤ j) (h' : j ≤ k) :
    wallProduct Y C v i k (h.trans h') = wallProduct Y C v i j h ≫ wallProduct Y C v j k h' :=
  (ComposableArrows.mkOfObjOfMapSucc (fun l ↦ Y v (some l)) (C v)).map_comp (homOfLE h) (homOfLE h')

@[simp] theorem wallProduct_adjacent (v : Λ) (i : Fin n) :
    wallProduct Y C v i.castSucc i.succ (Nat.le_succ i.val) = C v i :=
  ComposableArrows.mkOfObjOfMapSucc_map_succ (fun k ↦ Y v (some k)) (C v) i.val i.isLt

/-- The long product includes the initial change of parabolic inside the moving Levi. -/
def initialProduct (v : Λ) (j : I) : Y v none ⟶ Y v (some j) :=
  B v ≫ wallProduct Y C v 0 j (Fin.zero_le _)

private def chainMap (v : Λ) : ∀ i j : Option I, Forward i j → (Y v i ⟶ Y v j)
  | none, none, _ => 𝟙 _
  | none, some j, _ => initialProduct Y B C v j
  | some _, none, h => False.elim h
  | some i, some j, h => wallProduct Y C v i j h

/-- The unique forward composites of the prescribed morphisms. No inverse of
a singular long operator is used. -/
def ofChain : AlgebraicKnappSteinFamily Y where
  regular _ := Forward
  operator := chainMap Y B C
  diagonal _ i := by cases i <;> simp [Forward]
  identity v i := by cases i <;> simp [chainMap]
  cocycle v i j k hij hjk hik := by
    cases i <;> cases j <;> cases k <;> simp only [Forward] at hij hjk hik <;>
      try contradiction
    · exact (Category.id_comp _).symm
    · exact (Category.id_comp _).symm
    · rename_i j k
      change initialProduct Y B C v k = initialProduct Y B C v j ≫ wallProduct Y C v j k hjk
      unfold initialProduct
      rw [wallProduct_add Y C v 0 j k (Fin.zero_le _) hjk, Category.assoc]
    · exact wallProduct_add Y C v _ _ _ hij hjk

theorem ofChain_first (v : Λ) :
    (ofChain Y B C).operator v none (some 0) trivial = B v := by
  change B v ≫ wallProduct Y C v 0 0 le_rfl = _
  simp

theorem ofChain_adjacent (v : Λ) (i : Fin n) :
    (ofChain Y B C).operator v (some i.castSucc) (some i.succ) (Nat.le_succ i.val) = C v i :=
  wallProduct_adjacent Y C v i

theorem ofChain_long (v : Λ) :
    (ofChain Y B C).operator v none (some (Fin.last n)) trivial =
      initialProduct Y B C v (Fin.last n) := rfl

end ClassicalFPP.AlgebraicKnappSteinFamily
