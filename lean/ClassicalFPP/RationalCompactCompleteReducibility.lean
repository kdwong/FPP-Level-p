import ClassicalFPP.CompactLeviLieReductive
import ClassicalFPP.CompactTangentCentralSemisimplicity
import ClassicalFPP.DiagonalPartOfLinearMap
import ClassicalFPP.SemisimpleCompleteReducibility
import ClassicalFPP.HarishChandraSubquotients
import ClassicalFPP.RationalConnectedIntertwiners

noncomputable section

open LieAlgebra LieModule Module TauCeti
open scoped TensorProduct

namespace ClassicalFPP

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {L : Type u} {V W : Type v} [LieRing L] [LieAlgebra ℂ L]
  [FiniteDimensional ℂ L] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] [LieRingModule L V] [LieModule ℂ L V]
  [LieRingModule L W] [LieModule ℂ L W]

private theorem central_toEnd_commutes (z : center ℂ L) (x : L) (v : V) :
    toEnd ℂ L V x (toEnd ℂ L V z.val v) = toEnd ℂ L V z.val (toEnd ℂ L V x v) := by
  have hz := (mem_maxTrivSubmodule ℂ L L z.val).mp z.property x
  change ⁅x, ⁅z.val, v⁆⁆ = ⁅z.val, ⁅x, v⁆⁆
  rw [leibniz_lie, hz, zero_lie, zero_add]

/-- A surjection of finite-dimensional modules for a reductive Lie
algebra splits if the centre acts diagonally on both modules. -/
theorem reductive_exists_equivariant_section [HasCentralRadical ℂ L]
    [FiniteDimensional ℂ V] (q : V →ₗ⁅ℂ,L⁆ W) (hq : Function.Surjective q)
    (hV : ∀ z : center ℂ L, (⨆ a : ℂ, (toEnd ℂ L V z.val).eigenspace a) = ⊤)
    (hW : ∀ z : center ℂ L, (⨆ a : ℂ, (toEnd ℂ L W z.val).eigenspace a) = ⊤) :
    ∃ s : W →ₗ⁅ℂ,L⁆ V, ∀ w, q (s w) = w := by
  classical
  let D := derivedSeries ℂ L 1
  letI : IsKilling ℂ D := isKilling_derivedSeries
  letI : LieRingModule D V := LieRingModule.compLieHom V D.incl
  letI : LieModule ℂ D V := LieModule.compLieHom V D.incl
  letI : LieRingModule D W := LieRingModule.compLieHom W D.incl
  letI : LieModule ℂ D W := LieModule.compLieHom W D.incl
  let f : V →ₗ⁅ℂ,D⁆ W := { toLinearMap := q.toLinearMap, map_lie' := fun {x w} ↦ q.map_lie x.val w }
  let I := f.ker
  obtain ⟨J, hJ⟩ := TauCeti.HasInvariantOutsideIrreducible.exists_isCompl
    (semisimple_hasInvariantOutsideIrreducible (L := D)) I
  let g : J →ₗ[ℂ] W := q.toLinearMap.comp J.toSubmodule.subtype
  have hg : Function.Bijective g := by
    constructor
    · apply LinearMap.ker_eq_bot.mp
      apply eq_bot_iff.mpr
      intro x hx
      have hi : (x : V) ∈ I := LieModuleHom.mem_ker.mpr (LinearMap.mem_ker.mp hx)
      have hbot : (x : V) ∈ (⊥ : LieSubmodule ℂ D V) :=
        hJ.inf_eq_bot ▸ (show (x : V) ∈ I ⊓ J from ⟨hi, x.property⟩)
      rw [Submodule.mem_bot]
      exact Subtype.ext ((LieSubmodule.mem_bot _).mp hbot)
    · intro w
      obtain ⟨v, rfl⟩ := hq w
      have hv : v ∈ I ⊔ J := hJ.sup_eq_top.symm ▸ LieSubmodule.mem_top v
      obtain ⟨i, hi, j, hj, rfl⟩ := (I.mem_sup J v).mp hv
      exact ⟨⟨j, hj⟩, (show q j = q (i + j) by
        have hi₀ : q i = 0 := LieModuleHom.mem_ker.mp hi
        rw [map_add, hi₀, zero_add])⟩
  let e := LinearEquiv.ofBijective g hg
  let s₀ := J.toSubmodule.subtype.comp e.symm.toLinearMap
  have hs₀ (w : W) : q (s₀ w) = w := e.apply_symm_apply w
  have hD₀ (x : D) (w : W) : s₀ ⁅(x : L), w⁆ = ⁅(x : L), s₀ w⁆ := by
    change (e.symm ⁅x, w⁆ : V) = (⁅x, e.symm w⁆ : J)
    apply congrArg Subtype.val
    apply e.injective
    rw [e.apply_symm_apply]
    change ⁅x, w⁆ = f ⁅x, s₀ w⁆
    exact (congrArg (fun y : W ↦ ⁅x, y⁆) (hs₀ w).symm).trans
      (f.map_lie x (s₀ w)).symm
  have hs (S : Finset (center ℂ L)) :
      ∃ s : W →ₗ[ℂ] V, (∀ w, q (s w) = w) ∧
        (∀ x : D, ∀ w, s ⁅(x : L), w⁆ = ⁅(x : L), s w⁆) ∧
        ∀ z ∈ S, ∀ w, s ⁅(z : L), w⁆ = ⁅(z : L), s w⁆ := by
    induction S using Finset.induction_on with
    | empty => exact ⟨s₀, hs₀, hD₀, by simp⟩
    | insert z S hnot ih =>
      obtain ⟨s, hqs, hd, hc⟩ := ih
      let A := toEnd ℂ L W z.val
      let B := toEnd ℂ L V z.val
      let t := diagonalPart A B (hW z) (hV z) s
      have hretain (x : L) (hx : ∀ w, s ⁅x, w⁆ = ⁅x, s w⁆) (w : W) :
          t ⁅x, w⁆ = ⁅x, t w⁆ :=
        diagonalPart_preserves_intertwining A B (hW z) (hV z) s
          (toEnd ℂ L W x) (toEnd ℂ L V x) (central_toEnd_commutes z x)
          (central_toEnd_commutes z x) hx w
      refine ⟨t, diagonalPart_rightInverse A B (hW z) (hV z) s q.toLinearMap hqs
        (fun w ↦ q.map_lie z.val w), fun x ↦ hretain x (hd x), ?_⟩
      intro y hy
      rcases Finset.mem_insert.mp hy with hyz | hy'
      · subst y
        exact diagonalPart_intertwines A B (hW z) (hV z) s
      · exact hretain y (hc y hy')
  let b := Module.finBasis ℂ (center ℂ L)
  obtain ⟨s, hqs, hd, hc⟩ := hs (Finset.univ.image b)
  have hcenter (z : center ℂ L) (w : W) :
      s ⁅(z : L), w⁆ = ⁅(z : L), s w⁆ := by
    let f₁ : center ℂ L →ₗ[ℂ] V :=
      s.comp (((toEnd ℂ L W).toLinearMap.comp (center ℂ L).toSubmodule.subtype).flip w)
    let f₂ : center ℂ L →ₗ[ℂ] V :=
      ((toEnd ℂ L V).toLinearMap.comp (center ℂ L).toSubmodule.subtype).flip (s w)
    have he : f₁ = f₂ := b.ext fun i ↦ hc (b i) (Finset.mem_image_of_mem b (Finset.mem_univ i)) w
    exact LinearMap.congr_fun he z
  refine ⟨{ toLinearMap := s, map_lie' := fun {x w} ↦ ?_ }, hqs⟩
  exact map_lie_of_forall_center_of_forall_derivedSeries ℂ L s
    (fun z hz ↦ hcenter ⟨z, hz⟩) (fun x hx ↦ hd ⟨x, hx⟩) x w

namespace RationalComodule

variable {A : Type u} [CommRing A] [HopfAlgebra ℂ A]

local notation "𝔨" => AlgebraicGroupLieAlgebra ℂ A

/-- Connectedness upgrades the tangent-equivariant section to a rational
section. -/
theorem isLinearlyReductive_of_tangent [FiniteDimensional ℂ 𝔨] [HasCentralRadical ℂ 𝔨]
    (hA : AlgebraicPointsSeparate A) (hconn : ∀ e : A, e * e = e → e = 0 ∨ e = 1)
    (hcenter : ∀ (M : Type u) [AddCommGroup M] [Module ℂ M]
      [TauCeti.Comodule ℂ A M] (z : center ℂ 𝔨),
      (⨆ a : ℂ, (lieAction M z.val).eigenspace a) = ⊤) :
    IsLinearlyReductive.{u} A := by
  intro M N _ _ _ _ _ _ _ q hq
  letI : FiniteDimensional ℂ N := Module.Finite.of_surjective q.toLinearMap hq
  letI : LieRingModule 𝔨 M := LieRingModule.compLieHom M (lieAction M)
  letI : LieModule ℂ 𝔨 M := LieModule.compLieHom M (lieAction M)
  letI : LieRingModule 𝔨 N := LieRingModule.compLieHom N (lieAction N)
  letI : LieModule ℂ 𝔨 N := LieModule.compLieHom N (lieAction N)
  let f : M →ₗ⁅ℂ,𝔨⁆ N :=
    { toLinearMap := q.toLinearMap
      map_lie' := fun {x m} ↦ (differential_natural x q m).symm }
  obtain ⟨s, hs⟩ := reductive_exists_equivariant_section f hq (hcenter M) (hcenter N)
  exact ⟨⟨s.toLinearMap, colinear_of_lieIntertwining_of_connected hA hconn s.toLinearMap
    (fun x m ↦ s.map_lie x m)⟩, hs⟩

end RationalComodule

namespace BottomLayerCartan

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} {Q : ProperThetaStableParabolic P B} {D : CompactWeightData P}
  (C : BottomLayerCartan D Q)

include C in
/-- The original compact group admits rational sections of finite-dimensional
surjections. -/
theorem ambient_isLinearlyReductive : RationalComodule.IsLinearlyReductive.{u} (ℂ ⊗[ℝ] A₀) := by
  let e := P.compactTangentEquiv.symm
  letI := FiniteDimensional.of_injective e.toLinearEquiv.toLinearMap e.injective
  letI := P.ambientTangent_hasCentralRadical
  exact RationalComodule.isLinearlyReductive_of_tangent C.ambientPoints C.ambientConnected
    (by intro M _ _ _ z; exact C.ambientCompact_center_eigenspaces_span (V := M) z)

include C in
/-- The original compact Levi group admits rational sections of
finite-dimensional surjections. -/
theorem levi_isLinearlyReductive : RationalComodule.IsLinearlyReductive.{u} B := by
  let e := C.compactLeviLieEquiv
  letI := FiniteDimensional.of_injective e.toLinearEquiv.toLinearMap e.injective
  letI := C.leviTangent_hasCentralRadical
  exact RationalComodule.isLinearlyReductive_of_tangent C.leviPoints C.leviConnected
    (by intro M _ _ _ z; exact C.leviCompact_center_eigenspaces_span (V := M) z)

end BottomLayerCartan

end ClassicalFPP
