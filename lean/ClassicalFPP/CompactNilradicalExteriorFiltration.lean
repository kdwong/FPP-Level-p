import ClassicalFPP.CompactGrading
import ClassicalFPP.CompactRadicalKillingDuality
import ClassicalFPP.ExteriorLieAction
import ClassicalFPP.ExteriorTangent
import ClassicalFPP.NilradicalCohomologyFiltration
import ClassicalFPP.SpectralActionFiltration
import ClassicalFPP.SpectralPartEigenbasis
import Mathlib.LinearAlgebra.Dual.Basis

noncomputable section

open ClassicalFPP.LieCochain ClassicalFPP.RationalComodule LieAlgebra Langlands.RealCoveringGroups WithConv
open scoped TensorProduct

set_option quotPrecheck false

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

universe u
variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} (Q : ProperThetaStableParabolic P B)

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "N" => P.k.comap Q.u.incl
local notation "T" => Q.u ⧸ (N).toSubmodule
local notation "p" => (N).toSubmodule.mkQ

private def radicalGrading : Module.End ℂ Q.u :=
  Q.radicalAction ⟨Q.grading, Q.levi_le_parabolic (Q.cartan_le_levi Q.grading.property)⟩

local notation "G" => radicalGrading Q

private theorem radicalGrading_coe (x : Q.u) :
    (G x : 𝔤) = ⁅(Q.grading : 𝔤), (x : 𝔤)⁆ :=
  Q.radical_lie _ x

private theorem radicalGrading_mem (x : Q.u) (hx : x ∈ (N).toSubmodule) :
    G x ∈ (N).toSubmodule := by
  change (G x : 𝔤) ∈ P.k
  rw [radicalGrading_coe]
  exact P.k.lie_mem Q.compactGradingElement.property hx

private def compactRadicalGrading : Module.End ℂ N :=
  (G).restrict fun x hx ↦ Q.radicalGrading_mem x hx

private def transverseRadicalGrading : Module.End ℂ T :=
  (N).toSubmodule.mapQ (N).toSubmodule G (fun x hx ↦ Q.radicalGrading_mem x hx)

local notation "H" => compactRadicalGrading Q
local notation "D" => transverseRadicalGrading Q
local notation "ρ" => quotientAdjointLieHom (N)

private theorem radicalGrading_lie (x y : Q.u) :
    G ⁅x, y⁆ = ⁅G x, y⁆ + ⁅x, G y⁆ := by
  apply Subtype.ext
  change (G ⁅x, y⁆ : 𝔤) = ⁅(G x : 𝔤), (y : 𝔤)⁆ + ⁅(x : 𝔤), (G y : 𝔤)⁆
  rw [radicalGrading_coe, radicalGrading_coe, radicalGrading_coe]
  exact leibniz_lie (Q.grading : 𝔤) (x : 𝔤) (y : 𝔤)

private theorem transverseRadicalGrading_action (x : N) (t : T) :
    D (ρ x t) = ρ (H x) t + ρ x (D t) := by
  obtain ⟨v, rfl⟩ := (N).toSubmodule.mkQ_surjective t
  change p (G ⁅(x : Q.u), v⁆) = p ⁅G (x : Q.u), v⁆ + p ⁅(x : Q.u), G v⁆
  rw [Q.radicalGrading_lie, map_add]

private theorem compactRadicalGrading_positive :
    (⨆ z ∈ {z : ℂ | 0 < z.re}, (H).eigenspace z) = ⊤ := by
  obtain ⟨I, b, d, hd⟩ := exists_eigenbasis_of_spectral_part Q.compactGradingAction
    {z : ℂ | 0 < z.re} Q.compactRadicalSubspace Q.compactRadicalSubspace_eq_gradingPart
  let b' := b.map Q.compactPositiveRadicalSpaceEquiv.symm
  apply top_unique
  rw [← b'.span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  refine Submodule.mem_iSup_of_mem (d i) (Submodule.mem_iSup_of_mem (hd i).1 ?_)
  apply Module.End.mem_eigenspace_iff.mpr
  apply Subtype.ext
  apply Subtype.ext
  change (G ((b' i : N) : Q.u) : 𝔤) = d i • (((b' i : N) : Q.u) : 𝔤)
  rw [radicalGrading_coe]
  exact congrArg (fun y : P.k ↦ (y : 𝔤)) (hd i).2

private theorem transverseRadicalGrading_diagonalizable :
    (⨆ z : ℂ, (D).eigenspace z) = ⊤ := by
  obtain ⟨I, b, d, hd⟩ := exists_eigenbasis_of_spectral_part Q.gradingAction
    {z : ℂ | 0 < z.re} Q.u.toSubmodule Q.radical_eq_gradingPart
  let S := ⨆ z : ℂ, (D).eigenspace z
  have hspan : (⊤ : Submodule ℂ Q.u) ≤ S.comap p := by
    rw [← b.span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change p (b i) ∈ S
    apply Submodule.mem_iSup_of_mem (d i)
    apply Module.End.mem_eigenspace_iff.mpr
    change p (G (b i)) = d i • p (b i)
    rw [← map_smul]
    apply congrArg p
    apply Subtype.ext
    change (G (b i) : 𝔤) = d i • (b i : 𝔤)
    rw [radicalGrading_coe]
    exact (hd i).2
  apply top_unique
  intro t _
  obtain ⟨v, rfl⟩ := (N).toSubmodule.mkQ_surjective t
  exact hspan (show v ∈ (⊤ : Submodule ℂ Q.u) from Submodule.mem_top)

private def dualEndomorphismLieHom (V : Type*) [AddCommGroup V] [Module ℂ V] :
    Module.End ℂ V →ₗ⁅ℂ⁆ Module.End ℂ (Module.Dual ℂ V) where
  toFun x := -x.dualMap
  map_add' x y := by
    apply LinearMap.ext
    intro f
    apply LinearMap.ext
    intro v
    simp only [LinearMap.neg_apply, LinearMap.add_apply, LinearMap.dualMap_apply, map_add, neg_add]
  map_smul' c x := by
    apply LinearMap.ext
    intro f
    apply LinearMap.ext
    intro v
    simp only [LinearMap.neg_apply, LinearMap.smul_apply, LinearMap.dualMap_apply, map_smul,
      smul_neg, RingHom.id_apply]
  map_lie' {x y} := by
    apply LinearMap.ext
    intro f
    apply LinearMap.ext
    intro v
    simp only [Ring.lie_def, LinearMap.neg_apply, LinearMap.sub_apply, Module.End.mul_apply,
      LinearMap.dualMap_apply, map_sub, map_neg, neg_neg]
    abel

local notation "W" => fun r ↦ Module.Dual ℂ (⋀[ℂ]^r T)

private def exteriorDualLieHom (r : ℕ) : Module.End ℂ T →ₗ⁅ℂ⁆ Module.End ℂ (W r) :=
  (dualEndomorphismLieHom _).comp (exteriorActionLieHom r)

/-- The grading of the dual transverse exterior coefficient in a fixed degree. -/
def transverseExteriorDualGrading (r : ℕ) : Module.End ℂ (W r) :=
  Q.exteriorDualLieHom r D

/-- The compact nilradical acts on the dual transverse exterior coefficient
by the contragredient of its quotient adjoint action. -/
def compactRadical_transverseExteriorDualAction (r : ℕ) : N →ₗ[ℂ] Module.End ℂ (W r) :=
  ((Q.exteriorDualLieHom r).comp (ρ)).toLinearMap

local notation "Γ" => transverseExteriorDualGrading Q
local notation "A" => compactRadical_transverseExteriorDualAction Q

private theorem dualExterior_diagonalizable
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (d₀ : Module.End ℂ V) (hd₀ : (⨆ z : ℂ, d₀.eigenspace z) = ⊤) (r : ℕ) :
    let dDual := (dualEndomorphismLieHom (⋀[ℂ]^r V)) (exteriorAction d₀ r)
    (⨆ z : ℂ, dDual.eigenspace z) = ⊤ := by
  classical
  dsimp only
  obtain ⟨I, b, d, hd⟩ := exists_eigenbasis_of_iSup_eq_top d₀ hd₀
  let _ : Fintype I := FiniteDimensional.fintypeBasisIndex b
  let _ : LinearOrder I := LinearOrder.lift' (Fintype.equivFin I) (Fintype.equivFin I).injective
  let E := b.exteriorPower r
  let wt : Set.powersetCard I r → ℂ := fun S ↦ ∑ i ∈ S.val, d i
  have hE (S : Set.powersetCard I r) : exteriorAction d₀ r (E S) = wt S • E S :=
    exteriorAction_eigenbasis d₀ b d hd r S
  let dDual := (dualEndomorphismLieHom (⋀[ℂ]^r V)) (exteriorAction d₀ r)
  have hDual (S : Set.powersetCard I r) : dDual (E.dualBasis S) = (-wt S) • E.dualBasis S := by
    apply E.ext
    intro U
    change -E.dualBasis S (exteriorAction d₀ r (E U)) = (-wt S) • (E.dualBasis S (E U))
    rw [hE, map_smul, Module.Basis.dualBasis_apply_self]
    by_cases h : U = S
    · subst U
      rw [neg_smul]
    · simp [h]
  apply top_unique
  rw [← E.dualBasis.span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  exact Submodule.mem_iSup_of_mem (-wt i) (Module.End.mem_eigenspace_iff.mpr (hDual i))

/-- In each degree the dual transverse exterior coefficient is spanned
by the eigenspaces of its grading. -/
theorem transverseExteriorDualGrading_diagonalizable (r : ℕ) :
    (⨆ z : ℂ, (Γ r).eigenspace z) = ⊤ :=
  dualExterior_diagonalizable D (Q.transverseRadicalGrading_diagonalizable) r

private theorem transverseExteriorDualGrading_action (r : ℕ) (x : N) (f : W r) :
    Γ r (A r x f) = A r (H x) f + A r x (Γ r f) := by
  have h : ⁅D, ρ x⁆ = ρ (H x) := by
    apply LinearMap.ext
    intro t
    change D (ρ x t) - ρ x (D t) = ρ (H x) t
    rw [Q.transverseRadicalGrading_action, add_sub_cancel_right]
  let L := Q.exteriorDualLieHom r
  have e : L (ρ (H x)) = ⁅L D, L (ρ x)⁆ :=
    (congrArg (fun b : Module.End ℂ T ↦ L b) h.symm).trans (L.map_lie D (ρ x))
  have hf := LinearMap.congr_fun e f
  change A r (H x) f = Γ r (A r x f) - A r x (Γ r f) at hf
  exact eq_add_of_sub_eq hf.symm

/-- The compact nilradical strictly raises the real part of the grading
on the dual transverse exterior coefficient. In particular, it acts
trivially on each quotient of the filtration by grading. -/
theorem compactRadical_transverseExteriorDualAction_strict (r : ℕ) (s : ℝ) (x : N) :
    (⨆ z ∈ {z : ℂ | s ≤ z.re}, (Γ r).eigenspace z).map (A r x) ≤
      ⨆ z ∈ {z : ℂ | s < z.re}, (Γ r).eigenspace z := by
  refine action_maps_eigenspaceSums H (Γ r) (A r) (Q.transverseExteriorDualGrading_action r)
    {z : ℂ | 0 < z.re} {z : ℂ | s ≤ z.re} {z : ℂ | s < z.re} ?_ x ?_
  · intro a ha b hb
    change 0 < a.re at ha
    change s ≤ b.re at hb
    change s < (a + b).re
    rw [Complex.add_re]
    exact lt_of_le_of_lt hb (lt_add_of_pos_left _ ha)
  · rw [Q.compactRadicalGrading_positive]
    exact Submodule.mem_top

section RationalFiltration

variable [P.pairCoordinates.Presentation] [Q.ambientPair.Presentation] (hB : AlgebraicPointsSeparate B)
  (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))

private local instance transverseExteriorFinite (r : ℕ) : FiniteDimensional ℂ (⋀[ℂ]^r T) :=
  Module.Finite.of_basis ((Module.finBasis ℂ T).exteriorPower r)

local notation "cT" => Q.transverseRadicalCoaction hB hC
local notation "cE" => exteriorPowerComodule (cT)

/-- The rational compact Levi coaction on the dual transverse exterior coefficient. -/
abbrev transverseExteriorDualCoaction (r : ℕ) : TauCeti.Comodule ℂ B (W r) :=
  finiteDual (cE r) hB

local notation "cD" => Q.transverseExteriorDualCoaction hB hC

private theorem radicalGrading_atPoint (k : B →ₐ[ℂ] ℂ) (x : Q.u) :
    atPoint k Q.radicalCoaction (G x) = G (atPoint k Q.radicalCoaction x) := by
  have he := congrArg (LinearMap.tensorComponent k.toLinearMap)
    (Q.compactLevi_gradingAction (x : 𝔤))
  change atPoint k Q.ambientPair.adjoint (Q.gradingAction (x : 𝔤)) =
    LinearMap.tensorComponent k.toLinearMap
      (TensorProduct.map Q.gradingAction LinearMap.id (Q.ambientPair.adjoint.coact (x : 𝔤))) at he
  rw [LinearMap.tensorComponent_map, LinearMap.comp_id] at he
  have hnat (v : Q.u) :
      atPoint k Q.ambientPair.adjoint (v : 𝔤) = (atPoint k Q.radicalCoaction v : 𝔤) :=
    atPoint_natural k Q.u.incl.toLinearMap Q.radical_adjoint v
  apply Subtype.ext
  change (atPoint k Q.radicalCoaction (G x) : 𝔤) = (G (atPoint k Q.radicalCoaction x) : 𝔤)
  rw [← hnat, radicalGrading_coe, radicalGrading_coe, ← hnat]
  exact he

private theorem transverseRadicalGrading_atPoint (k : B →ₐ[ℂ] ℂ) (t : T) :
    atPoint k (cT) (D t) = D (atPoint k (cT) t) := by
  obtain ⟨v, rfl⟩ := (N).toSubmodule.mkQ_surjective t
  have hnat (x : Q.u) : atPoint k (cT) (p x) = p (atPoint k Q.radicalCoaction x) :=
    atPoint_natural k p (Q.transverseRadicalCoaction_projection hB hC) x
  change atPoint k (cT) (p (G v)) = D (atPoint k (cT) (p v))
  rw [hnat, hnat, Q.radicalGrading_atPoint]
  rfl

set_option maxHeartbeats 600000 in
private theorem exteriorDualGrading_atPoint
    {V : Type*} [AddCommGroup V] [Module ℂ V] (c : TauCeti.Comodule ℂ B V)
    (d : Module.End ℂ V) (hd : ∀ k : B →ₐ[ℂ] ℂ, ∀ v, atPoint k c (d v) = d (atPoint k c v))
    (r : ℕ) [FiniteDimensional ℂ (⋀[ℂ]^r V)] (k : B →ₐ[ℂ] ℂ) (f : Module.Dual ℂ (⋀[ℂ]^r V)) :
    let dc := finiteDual (exteriorPowerComodule c r) hB
    let D' := (dualEndomorphismLieHom (⋀[ℂ]^r V)) (exteriorAction d r)
    D' (atPoint k dc f) = atPoint k dc (D' f) := by
  let E := exteriorAction d r
  let ce := exteriorPowerComodule c r
  let de := finiteDual ce hB
  let D' := (dualEndomorphismLieHom (⋀[ℂ]^r V)) E
  let a : WithConv (B →ₐ[ℂ] ℂ) := toConv k
  have hE (v : ⋀[ℂ]^r V) :
      atPoint (a⁻¹).ofConv ce (E v) = E (atPoint (a⁻¹).ofConv ce v) := by
    have hMap : atPoint (a⁻¹).ofConv ce = exteriorPower.map r (atPoint (a⁻¹).ofConv c) :=
      exteriorPower_atPoint c (a⁻¹).ofConv r
    rw [hMap]
    exact exteriorAction_natural _ d d (hd _) r v
  have hf (g : Module.Dual ℂ (⋀[ℂ]^r V)) (v : ⋀[ℂ]^r V) : D' g v = -g (E v) := rfl
  apply LinearMap.ext
  intro v
  change D' (atPoint a.ofConv de f) v = atPoint a.ofConv de (D' f) v
  rw [hf, finiteDual_atPoint ce hB a f, finiteDual_atPoint ce hB a (D' f), hf, hE]

private def spectralSubcomodule {V : Type*} [AddCommGroup V] [Module ℂ V]
    (c : TauCeti.Comodule ℂ B V) (d : Module.End ℂ V)
    (hd : ∀ k : B →ₐ[ℂ] ℂ, ∀ v, d (atPoint k c v) = atPoint k c (d v)) (S : Set ℂ) :
    let _ := c
    TauCeti.Subcomodule ℂ B V :=
  subcomoduleOfAlgebraicPoints hB c (⨆ z ∈ S, d.eigenspace z) (by
    intro k v hv
    let F := ⨆ z ∈ S, d.eigenspace z
    have hle : F ≤ F.comap (atPoint k c) := by
      refine iSup₂_le fun z hz f hf ↦ ?_
      change atPoint k c f ∈ F
      refine Submodule.mem_iSup_of_mem z (Submodule.mem_iSup_of_mem hz ?_)
      apply Module.End.mem_eigenspace_iff.mpr
      rw [hd, Module.End.mem_eigenspace_iff.mp hf, map_smul]
    exact hle hv)

/-- Any sum of eigenspaces of the dual transverse grading is a rational
compact Levi submodule of the dual exterior coefficient. -/
def transverseExteriorDualSpectralSubcomodule (r : ℕ) (S : Set ℂ) :
    let _ := cD r
    TauCeti.Subcomodule ℂ B (W r) :=
  spectralSubcomodule hB (cD r) (Γ r)
    (exteriorDualGrading_atPoint hB (cT) D (Q.transverseRadicalGrading_atPoint hB hC) r) S

theorem transverseExteriorDualSpectralSubcomodule_toSubmodule (r : ℕ) (S : Set ℂ) :
    let _ := cD r
    (Q.transverseExteriorDualSpectralSubcomodule hB hC r S).toSubmodule =
      ⨆ z ∈ S, (Γ r).eigenspace z := rfl

local notation "Fge" => fun r s ↦ Q.transverseExteriorDualSpectralSubcomodule hB hC r
  {z : ℂ | s ≤ z.re}
local notation "Fgt" => fun r s ↦ Q.transverseExteriorDualSpectralSubcomodule hB hC r
  {z : ℂ | s < z.re}

private def higherSubmoduleInFiltration
    {V : Type*} [AddCommGroup V] [Module ℂ V] [TauCeti.Comodule ℂ B V]
    (F S : TauCeti.Subcomodule ℂ B V) :
    let _ := F.instComodule
    TauCeti.Subcomodule ℂ B F := by
  let _ := F.instComodule
  let _ := RationalComodule.quotient S
  exact RationalComodule.kernel ((quotientMap S).comp F.subtype)

/-- The strictly higher part of the grading, as a subcomodule of the
filtration term at the given real threshold. -/
def transverseExteriorDualHigherSubmodule (r : ℕ) (s : ℝ) :
    let _ := cD r
    let _ := (Fge r s).instComodule
    TauCeti.Subcomodule ℂ B (Fge r s) := by
  let _ := cD r
  exact higherSubmoduleInFiltration (Fge r s) (Fgt r s)

local notation "Higher" => Q.transverseExteriorDualHigherSubmodule hB hC

/-- The rational compact Levi module at one real degree of the
filtration of the dual transverse exterior coefficient. -/
abbrev transverseExteriorDualGradeCoaction (r : ℕ) (s : ℝ) :
    let _ := cD r
    let _ := (Fge r s).instComodule
    TauCeti.Comodule ℂ B ((Fge r s) ⧸ (Higher r s).carrier) := by
  let _ := cD r
  let _ := (Fge r s).instComodule
  exact RationalComodule.quotient (Higher r s)

private theorem compactRadical_transverseExteriorDualAction_mem_higher (r : ℕ) (s : ℝ)
    (x : N) :
    let _ := cD r
    ∀ f : Fge r s, A r x f.val ∈ Fgt r s := by
  dsimp only
  let _ := cD r
  intro f
  exact Q.compactRadical_transverseExteriorDualAction_strict r s x ⟨f.val, f.property, rfl⟩

/-- The compact nilradical acts on each filtration term and acts by
zero on its quotient by the strictly higher term. -/
theorem compactRadical_transverseExteriorDualGrade_zero (r : ℕ) (s : ℝ)
    (x : N) :
    let _ := cD r
    let _ := (Fge r s).instComodule
    ∀ f : Fge r s,
    ∃ g : Fge r s, g.val = A r x f.val ∧ (Higher r s).carrier.mkQ g = 0 := by
  dsimp only
  let _ := cD r
  let _ := (Fge r s).instComodule
  intro f
  have hg := Q.compactRadical_transverseExteriorDualAction_mem_higher hB hC r s x f
  have hle :
      (Fgt r s).toSubmodule ≤ (Fge r s).toSubmodule :=
    iSup₂_le fun z hz ↦ le_iSup_of_le z (le_iSup_of_le (show s ≤ z.re from
      (show s < z.re from hz).le) le_rfl)
  refine ⟨⟨A r x f.val, hle hg⟩, rfl, Submodule.Quotient.mk_eq_zero _ |>.mpr ?_⟩
  change (Fgt r s).carrier.mkQ (A r x f.val) = 0
  exact (Submodule.Quotient.mk_eq_zero _).mpr hg

end RationalFiltration

end ClassicalFPP.ProperThetaStableParabolic
