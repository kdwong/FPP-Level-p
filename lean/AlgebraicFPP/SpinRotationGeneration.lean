import SharedGK.Modules.Basic
import AlgebraicFPP.SpinRowDerivative
import ClassicalFPP.SpinAxisSpan
import Mathlib.Data.List.Induction

/-! On each nonzero-dimensional orthogonal factor, products of the plane
generators span all endomorphisms of a spin row. -/

noncomputable section
open Module Representation CliffordAlgebra Langlands.RealCoveringGroups
  Langlands.ClassicalAndExceptionalGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 740000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven.Axes
open SpinClifford
variable {n c : ℕ}

open LieAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

variable {V : Type} [AddCommGroup V] [Module ℂ V]
  (F : CliffordAlgebra (form (Fin n)) →ₐ[ℂ] End ℂ V)
variable (ε : ℂ)

def PlaneGeneration (T : Fin n → Fin n → End ℂ V) : Prop :=
  ∀ S : Submodule ℂ (End ℂ V), 1 ∈ S →
    (∀ i j, i ≠ j → ∀ x ∈ S, T i j * x ∈ S) → ∀ x, x ∈ S

def FullEvenAction : Prop :=
  ∀ T : End ℂ (spinRow F ε), ∃ a : CliffordAlgebra.even (form (Fin n)),
    ∀ x : spinRow F ε, F a.val x.val = (T x).val

theorem exists_full_rows (n : ℕ) (hn : 0 < n) :
    ∃ F : CliffordAlgebra (form (Fin n)) →ₐ[ℂ] End ℂ (standardSpace (Fin n)),
      ∀ ε : ℂ, ε*ε = 1 → FullEvenAction F ε := by
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  by_cases he : Even (Fintype.card (Fin n))
  · let e := evenCliffordEquiv he
    refine ⟨e.toAlgHom,fun ε hε ↦ ?_⟩
    unfold FullEvenAction spinRow
    rw [if_pos he]
    intro T
    have hΩ := normalizedCoordinateCliffordVolume_sq (form (Fin n))
      (Pi.basisFun ℂ (Fin n)) form_ortho form_coordinate
    obtain ⟨a,ha⟩ := evenCliffordVolumeAction_surjective (form (Fin n))
      (Pi.basisFun ℂ (Fin n)) form_ortho e he hΩ ε hε T
    exact ⟨a,fun x ↦ congrArg Subtype.val (LinearMap.congr_fun ha x)⟩
  have ho := Nat.not_even_iff_odd.mp he
  refine ⟨oddCliffordAction ho,fun ε _ ↦ ?_⟩
  unfold FullEvenAction spinRow
  rw [if_neg he]
  intro T
  let e : (⊤ : Submodule ℂ (standardSpace (Fin n))) ≃ₗ[ℂ] standardSpace (Fin n) :=
    Submodule.topEquiv
  obtain ⟨a,ha⟩ := oddCliffordAction_even_surjective ho (e.conj T)
  exact ⟨a,fun x ↦ LinearMap.congr_fun ha x.val⟩

private theorem row_pair_end (i j : Fin n) (x : spinRow F ε) :
    coordinate F i (coordinate F j x.val) =
      (((-2 : ℂ) • rowGenerator F ε i j) x).val := by
  change (coordinate F i * coordinate F j) x.val = (-2 : ℂ) • rotation F i j x.val
  rw [SpinClifford.rotation,LinearMap.smul_apply,smul_smul]
  norm_num

theorem generate_row (hF : FullEvenAction F ε) : PlaneGeneration (rowGenerator F ε) := by
  intro S h₀ hstep T
  obtain ⟨a,ha⟩ := hF T
  let R := fun a : CliffordAlgebra (form (Fin n)) ↦
    ∃ L ∈ S, ∀ x : spinRow F ε, F a x.val = (L x).val
  let op := fun i : Fin n ↦ CliffordAlgebra.ι (form (Fin n)) (Pi.basisFun ℂ _ i)
  have hr (l : List (Fin n)) (he : Even l.length) : R (l.map op).prod := by
    induction l using List.twoStepInduction with
    | nil => exact ⟨1,h₀,fun x ↦ by simp⟩
    | singleton i => simp at he
    | cons_cons i j l ih _ =>
      have h : Even l.length := by
        obtain ⟨r,hr⟩ := he
        simp only [List.length_cons] at hr
        exact ⟨r-1,by omega⟩
      obtain ⟨L,hL,hx⟩ := ih h
      simp only [List.map_cons,List.prod_cons]
      by_cases hij : i = j
      · subst j
        refine ⟨-L,S.neg_mem hL,fun x ↦ ?_⟩
        rw [map_mul,map_mul,End.mul_apply,End.mul_apply,hx]
        exact coordinate_square_apply F i (L x).val
      refine ⟨(-2 : ℂ) • (rowGenerator F ε i j * L),
        S.smul_mem _ (hstep i j hij L hL),fun x ↦ ?_⟩
      rw [map_mul,map_mul,End.mul_apply,End.mul_apply,hx]
      exact row_pair_end F ε i j (L x)
  let B := complexCliffordOrderedEvenBasis (form (Fin n)) (Pi.basisFun ℂ _) form_ortho
  have hev (a : CliffordAlgebra.even (form (Fin n))) : R a.val := by
    have hs : a ∈ Submodule.span ℂ (Set.range B) := by rw [B.span_eq]; exact Submodule.mem_top
    induction hs using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨s,rfl⟩ := hb
      let e := Set.powersetCard.orderIsoOfFin (Set.powersetCard.ofCard (s := s.val) rfl)
      let l := List.ofFn fun k : Fin s.val.card ↦ (e k : Fin n)
      have hb : (B s).val = (l.map op).prod := by
        dsimp only [B,l]
        rw [complexCliffordOrderedEvenBasis_val,orderedBasis_as_product,List.map_ofFn]
        rfl
      rw [hb]
      exact hr l (by rw [show l.length = s.val.card from List.length_ofFn]; exact s.property)
    | zero => exact ⟨0,S.zero_mem,fun x ↦ by simp⟩
    | add a b _ _ ha hb =>
      obtain ⟨L,hL,hx⟩ := ha
      obtain ⟨M,hM,hy⟩ := hb
      refine ⟨L+M,S.add_mem hL hM,fun x ↦ ?_⟩
      change F (a.val+b.val) x.val = (L x).val + (M x).val
      rw [map_add,LinearMap.add_apply,hx,hy]
    | smul z a _ ha =>
      obtain ⟨L,hL,hx⟩ := ha
      refine ⟨z • L,S.smul_mem _ hL,fun x ↦ ?_⟩
      change F (z • a.val) x.val = z • (L x).val
      rw [map_smul,LinearMap.smul_apply,hx]
  obtain ⟨L,hL,hx⟩ := hev a
  have h : T = L := LinearMap.ext fun x ↦ Subtype.ext ((ha x).symm.trans (hx x))
  exact h.symm ▸ hL

end ClassicalFPP.SectionSeven.Axes
