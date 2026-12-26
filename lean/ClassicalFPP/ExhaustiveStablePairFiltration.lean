import ClassicalFPP.ParabolicCompactInducedGradedPair
import Mathlib.CategoryTheory.Functor.OfSequence

noncomputable section

set_option quotPrecheck false

open CategoryTheory CategoryTheory.Limits ClassicalFPP.RationalComodule

namespace ClassicalFPP.GKModule

universe u

variable {B g : Type u} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  {P : PairCoordinates B g} (hB : AlgebraicPointsSeparate B) (X : GKModule.{u} P)
  (S : ℕ → X.StableSubmodule)
  (hS : letI := X.coaction; Monotone fun n ↦ (S n).carrier.toSubmodule)

local notation:max "i" n:arg => StableSubmodule.inclusionMorphism (S n) (S (n + 1)) (hS (Nat.le_succ n))
local notation "F" => Functor.ofSequence (fun n ↦ i n)
local notation:max "j" n:arg => ofMap (S n).inclusion (S n).inclusion_intertwines

/-- The cocone of inclusions of a sequence of stable submodules. -/
def stableFiltrationCocone : Cocone F :=
  ⟨X, NatTrans.ofSequence (fun n ↦ j n) (by
    intro n
    rw [Functor.ofSequence_map_homOfLE_succ, Functor.const_obj_map]
    exact hom_ext rfl)⟩

private theorem stableFiltration_map_val {m n : ℕ} (h : m ≤ n) (x : (S m).asGKModule.V) :
    (linearMap ((F).map (homOfLE h)) x).val = x.val :=
  congrArg (fun f : (S m).asGKModule ⟶ X ↦ linearMap f x)
    ((stableFiltrationCocone X S hS).w (homOfLE h))

/-- A sequence of stable submodules with union equal to the full
space has colimit the original joint module. -/
def stableFiltrationIsColimit
    (hcover : ∀ x : X.V, ∃ n, letI := X.coaction; x ∈ (S n).carrier.toSubmodule) :
    IsColimit (stableFiltrationCocone X S hS) := by
  classical
  letI := X.coaction
  refine IsColimit.mk (fun s ↦ ?_) ?_ ?_
  · let v (x : X.V) := (hcover x).choose
    let q (n : ℕ) := linearMap (s.ι.app n)
    have hcomp {m n : ℕ} (h : m ≤ n) (x : (S m).asGKModule.V)
        (y : (S n).asGKModule.V) (hy : y.val = x.val) : q n y = q m x := by
      have he : linearMap ((F).map (homOfLE h)) x = y :=
        Subtype.ext ((stableFiltration_map_val X S hS h x).trans hy.symm)
      have hw := congrArg (fun a : (S m).asGKModule ⟶ s.pt ↦ linearMap a x) (s.w (homOfLE h))
      exact (congrArg (q n) he.symm).trans hw
    let f (x : X.V) := q (v x) ⟨x, (hcover x).choose_spec⟩
    have hf (n : ℕ) (x : (S n).asGKModule.V) : f x.val = q n x := by
      let m := max n (v x.val)
      let y : (S m).asGKModule.V := ⟨x.val, hS (le_max_left _ _) x.property⟩
      exact (hcomp (le_max_right _ _) ⟨x.val, (hcover x.val).choose_spec⟩ y rfl).symm.trans
        (hcomp (le_max_left _ _) x y rfl)
    let D : X.V →ₗ[ℂ] s.pt.V :=
      { toFun := f
        map_add' := by
          intro x y
          let n := max (v x) (v y)
          let x₀ : (S n).asGKModule.V := ⟨x, hS (le_max_left _ _) (hcover x).choose_spec⟩
          let y₀ : (S n).asGKModule.V := ⟨y, hS (le_max_right _ _) (hcover y).choose_spec⟩
          exact (hf n (x₀ + y₀)).trans ((q n).map_add x₀ y₀ |>.trans
            (congrArg₂ (· + ·) (hf n x₀).symm (hf n y₀).symm))
        map_smul' := by
          intro a x
          let x₀ : (S (v x)).asGKModule.V := ⟨x, (hcover x).choose_spec⟩
          exact (hf (v x) (a • x₀)).trans ((q (v x)).map_smul a x₀ |>.trans
            (congrArg (a • ·) (hf (v x) x₀).symm)) }
    refine ofMap D ⟨?_, ?_⟩
    · intro z x
      let x₀ : (S (v x)).asGKModule.V := ⟨x, (hcover x).choose_spec⟩
      exact (hf _ ((S (v x)).asGKModule.action z x₀)).trans
        (((morphism_intertwines (s.ι.app (v x))).1 z x₀).trans
          (congrArg (s.pt.action z) (hf _ x₀).symm))
    · symm
      apply colinear_of_algebraicPoints hB
      intro p x
      let x₀ : (S (v x)).asGKModule.V := ⟨x, (hcover x).choose_spec⟩
      have h₀ := atPoint_natural p (S (v x)).inclusion (S (v x)).inclusion_intertwines.2.symm x₀
      have hq := atPoint_natural p (q (v x)) (morphism_intertwines (s.ι.app (v x))).2.symm x₀
      exact (congrArg D h₀).trans
        ((hf _ (atPoint p (S (v x)).asGKModule.coaction x₀)).trans
          (hq.symm.trans (congrArg (atPoint p s.pt.coaction) (hf _ x₀).symm)))
  · intro s n
    apply hom_ext
    apply LinearMap.ext
    intro x
    let m := (hcover x.val).choose
    let k := max m n
    let y : (S m).asGKModule.V := ⟨x.val, (hcover x.val).choose_spec⟩
    change linearMap (s.ι.app m) y = linearMap (s.ι.app n) x
    have he :
        linearMap ((F).map (homOfLE (le_max_left m n))) y =
          linearMap ((F).map (homOfLE (le_max_right m n))) x :=
      Subtype.ext ((stableFiltration_map_val X S hS (le_max_left m n) y).trans
        (stableFiltration_map_val X S hS (le_max_right m n) x).symm)
    have hy := congrArg (fun a : (S m).asGKModule ⟶ s.pt ↦ linearMap a y)
      (s.w (homOfLE (le_max_left m n)))
    have hx := congrArg (fun a : (S n).asGKModule ⟶ s.pt ↦ linearMap a x)
      (s.w (homOfLE (le_max_right m n)))
    change linearMap (s.ι.app k) (linearMap ((F).map (homOfLE (le_max_left m n))) y) =
      linearMap (s.ι.app m) y at hy
    change linearMap (s.ι.app k) (linearMap ((F).map (homOfLE (le_max_right m n))) x) =
      linearMap (s.ι.app n) x at hx
    rw [← hy, ← hx]
    exact congrArg (linearMap (s.ι.app k)) he
  · intro s m hm
    apply hom_ext
    apply LinearMap.ext
    intro x
    let n := (hcover x).choose
    let y : (S n).asGKModule.V := ⟨x, (hcover x).choose_spec⟩
    exact congrArg (fun a : (S n).asGKModule ⟶ s.pt ↦ linearMap a y) (hm n)

end ClassicalFPP.GKModule
