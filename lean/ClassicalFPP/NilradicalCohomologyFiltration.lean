import ClassicalFPP.LeviNilradicalCohomology
import ClassicalFPP.RationalMixedCochains
import ClassicalFPP.NoncompactRadicalCoaction
import ClassicalFPP.RationalMixedRestriction
import ClassicalFPP.TransverseCochainGradeIso

noncomputable section

open WithConv ClassicalFPP.LieCochain ClassicalFPP.RationalComodule Langlands.RealCoveringGroups
open scoped TensorProduct

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing
universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (hB : AlgebraicPointsSeparate B) (X : Representations.{u} Q.ambientPair)

local notation "N" => P.k.comap Q.u.incl
local notation "T" => Q.u ⧸ (P.k.comap Q.u.incl).toSubmodule
local notation "J" => Q.nilradicalComplexAtLevi hB X
local notation "E" => Q.nilradicalCochainEval hB X

/-- The action on nilradical cochains is the usual action on the values and
the inverse adjoint action on the arguments. -/
theorem nilradicalCochainEval_atPoint (p : WithConv (B →ₐ[ℂ] ℂ))
    (n : ℕ) (z : ((J).term n).V) :
    E n (atPoint p.ofConv ((J).term n).coaction z) =
      (atPoint p.ofConv X.coaction).compAlternatingMap
        ((E n z).compLinearMap (atPoint (p⁻¹).ofConv Q.radicalCoaction)) := by
  letI : FiniteDimensional ℂ (Q.radicalLeviModule hB).V := inferInstanceAs (FiniteDimensional ℂ Q.u)
  have h := cochainPairEval_atPoint hB (Q.radicalLeviModule hB) (Q.leviRestriction X) p n z
  rw [leviRestriction_coaction, radicalLeviModule_coaction] at h
  exact h

/-- The filtration by the number of arguments transverse to the compact nilradical. -/
def nilradicalCochainFiltration (n p : ℕ) : Submodule ℂ ((J).term n).V :=
  (transverseCochainFiltration (N).toSubmodule n p).comap (E n).toLinearMap

/-- The nilradical differential preserves the filtration by noncompact degree. -/
theorem nilradicalDifferential_mem_filtration (n p : ℕ) {z : ((J).term n).V}
    (hz : z ∈ Q.nilradicalCochainFiltration hB X n p) :
    (J).d n z ∈ Q.nilradicalCochainFiltration hB X (n + 1) p := by
  change E (n + 1) ((J).d n z) ∈ transverseCochainFiltration (N).toSubmodule (n + 1) p
  rw [Q.nilradicalCochainEval_d]
  exact differential_mem_transverseCochainFiltration (N).toSubmodule
    (X.action.comp Q.u.incl).toLinearMap (LieAlgebra.ad ℂ Q.u).toLinearMap
    (fun y z ↦ (lie_skew z y).symm) (fun hy hz ↦ (N).lie_mem hy hz) hz

/-- The coefficient representation for compact nilradical cohomology
in a fixed noncompact degree. -/
def compactRadicalCochainCoefficient (r : ℕ) :
    N →ₗ⁅ℂ⁆ Module.End ℂ ((⋀[ℂ]^r T) →ₗ[ℂ] X.V) :=
  mixedQuotientCochainAction (N) (LieHom.id : N →ₗ⁅ℂ⁆ N) (X.action.comp Q.u.incl) r

set_option maxHeartbeats 900000 in
/-- In the quotient of consecutive filtration terms, the coboundary
is the compact nilradical coboundary with the transverse exterior coefficient. -/
theorem nilradicalDifferential_mixedRestriction (s : T →ₗ[ℂ] Q.u)
    (hs : ∀ t, (N).toSubmodule.mkQ (s t) = t)
    (a r : ℕ) {z : ((J).term (a + r)).V}
    (hz : z ∈ Q.nilradicalCochainFiltration hB X (a + r) r) :
    mixedCochainRestriction (N).incl.toLinearMap s (a + 1) r
        ((E (a + r + 1) ((J).d (a + r) z)).domDomCongr
          (finCongr (Nat.add_right_comm a 1 r).symm)) =
      differential (Q.compactRadicalCochainCoefficient X r).toLinearMap
        (LieAlgebra.ad ℂ N).toLinearMap a
        (mixedCochainRestriction (N).incl.toLinearMap s a r (E (a + r) z)) := by
  let restrict (f : Cochain Q.u X.V (a + r + 1)) :=
    mixedCochainRestriction (N).incl.toLinearMap s (a + 1) r
      (f.domDomCongr (finCongr (Nat.add_right_comm a 1 r).symm))
  refine (congrArg restrict (Q.nilradicalCochainEval_d hB X (a + r) z)).trans ?_
  exact mixedCochainRestriction_quotient_differential (N) (LieHom.id : N →ₗ⁅ℂ⁆ N)
    (X.action.comp Q.u.incl) s hs a r (E (a + r) z) hz

private theorem compactRadical_atPoint_stable (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))
    (p : B →ₐ[ℂ] ℂ) (y : Q.u) (hy : y ∈ (N).toSubmodule) :
    atPoint p Q.radicalCoaction y ∈ (N).toSubmodule := by
  let k : P.k := ⟨(y : ℂ ⊗[ℝ] g₀), hy⟩
  have h := atPoint_natural p P.k.incl.toLinearMap (Q.compactLieAtLeviGroup_adjoint hC) k
  have e := atPoint_natural p Q.u.incl.toLinearMap Q.radical_adjoint y
  change (atPoint p Q.radicalCoaction y : ℂ ⊗[ℝ] g₀) ∈ P.k
  change atPoint p Q.ambientPair.adjoint (y : ℂ ⊗[ℝ] g₀) =
    (atPoint p (Q.compactLieAtLeviGroup hC).adjoint k : ℂ ⊗[ℝ] g₀) at h
  change atPoint p Q.ambientPair.adjoint (y : ℂ ⊗[ℝ] g₀) =
    (atPoint p Q.radicalCoaction y : ℂ ⊗[ℝ] g₀) at e
  rw [e.symm.trans h]
  exact (atPoint p (Q.compactLieAtLeviGroup hC).adjoint k).property

set_option maxHeartbeats 600000 in
/-- Each filtration term is stable under the rational compact Levi action. -/
def nilradicalCochainFiltrationSubcomodule (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))
    (n r : ℕ) :
    letI := ((J).term n).coaction
    TauCeti.Subcomodule ℂ B ((J).term n).V := by
  let _ := ((J).term n).coaction
  refine subcomoduleOfAlgebraicPoints hB ((J).term n).coaction
    (Q.nilradicalCochainFiltration hB X n r) ?_
  intro p z hz
  let t := toConv p
  change E n (atPoint t.ofConv ((J).term n).coaction z) ∈
    transverseCochainFiltration (N).toSubmodule n r
  have e : E n (atPoint t.ofConv ((J).term n).coaction z) =
      (atPoint t.ofConv X.coaction).compAlternatingMap
        ((E n z).compLinearMap (atPoint (t⁻¹).ofConv Q.radicalCoaction)) :=
    Q.nilradicalCochainEval_atPoint hB X t n z
  intro v hv
  rw [e]
  change atPoint t.ofConv X.coaction ((E n z) (atPoint (t⁻¹).ofConv Q.radicalCoaction ∘ v)) = 0
  have hf : E n z ∈ transverseCochainFiltration (N).toSubmodule n r := hz
  rw [hf _ ((outsideCount_map_le (N).toSubmodule _ (compactRadical_atPoint_stable Q hC _)
    v).trans_lt hv), map_zero]

/-- Mixed restriction has kernel equal to the next filtration term. -/
theorem nilradicalMixedRestriction_eq_zero_iff (s : T →ₗ[ℂ] Q.u)
    (hs : ∀ t, (N).toSubmodule.mkQ (s t) = t) (a r : ℕ) {z : ((J).term (a + r)).V}
    (hz : z ∈ Q.nilradicalCochainFiltration hB X (a + r) r) :
    mixedCochainRestriction (N).incl.toLinearMap s a r (E (a + r) z) = 0 ↔
      z ∈ Q.nilradicalCochainFiltration hB X (a + r) (r + 1) :=
  (mem_next_transverseCochainFiltration_iff (N).toSubmodule s hs
    (f := E (a + r) z) hz).symm

set_option maxHeartbeats 750000 in
/-- Every mixed cochain is the restriction of a cochain in the corresponding filtration term. -/
theorem exists_nilradicalCochain_of_mixedRestriction (s : T →ₗ[ℂ] Q.u)
    (hs : ∀ t, (N).toSubmodule.mkQ (s t) = t) (a r : ℕ)
    (g : Cochain N ((⋀[ℂ]^r T) →ₗ[ℂ] X.V) a) :
    ∃ z : ((J).term (a + r)).V, z ∈ Q.nilradicalCochainFiltration hB X (a + r) r ∧
      mixedCochainRestriction (N).incl.toLinearMap s a r (E (a + r) z) = g := by
  let L : Submodule ℂ Q.u := (N).toSubmodule
  let g' : Cochain L ((⋀[ℂ]^r (Q.u ⧸ L)) →ₗ[ℂ] X.V) a := g
  obtain ⟨q, hq⟩ := (transverseCochainGradeRestriction_bijective (V := X.V) L s hs a r).2 g'
  obtain ⟨f, rfl⟩ := Submodule.mkQ_surjective _ q
  let z := (E (a + r)).symm f.val
  have he : E (a + r) z = f.val := (E (a + r)).apply_symm_apply f.val
  refine ⟨z, ?_, ?_⟩
  · change E (a + r) z ∈ transverseCochainFiltration (N).toSubmodule (a + r) r
    exact he.symm ▸ f.property
  · exact (congrArg (fun v ↦ mixedCochainRestriction (N).incl.toLinearMap s a r v) he).trans hq

section Graded

variable (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))

private abbrev compactRadicalSubcomodule :
    letI := Q.radicalCoaction
    TauCeti.Subcomodule ℂ B Q.u :=
  subcomoduleOfAlgebraicPoints hB Q.radicalCoaction (N).toSubmodule
    (compactRadical_atPoint_stable Q hC)

/-- The compact Levi coaction on the quotient of the nilradical by its compact part. -/
abbrev transverseRadicalCoaction : TauCeti.Comodule ℂ B T :=
  letI := Q.radicalCoaction
  RationalComodule.quotient (compactRadicalSubcomodule Q hB hC)

local notation "dN" => Q.compactRadicalComodule hC hB
local notation "dT" => Q.transverseRadicalCoaction hB hC

theorem transverseRadicalCoaction_projection :
    ((N).toSubmodule.mkQ.rTensor B).comp Q.radicalCoaction.coact =
      (dT).coact.comp (N).toSubmodule.mkQ := by
  let _ := Q.radicalCoaction
  let S := compactRadicalSubcomodule Q hB hC
  let _ : TauCeti.Comodule ℂ B (Q.u ⧸ S.carrier) := RationalComodule.quotient S
  exact (RationalComodule.quotientMap S).map_coact

private local instance transverseRadicalExteriorFinite (r : ℕ) : FiniteDimensional ℂ (⋀[ℂ]^r T) :=
  Module.Finite.of_basis ((Module.finBasis ℂ T).exteriorPower r)

/-- The rational compact Levi coaction in the mixed description of a graded term. -/
abbrev gradedNilradicalCochainCoaction (a r : ℕ) :
    TauCeti.Comodule ℂ B (Cochain N ((⋀[ℂ]^r T) →ₗ[ℂ] X.V) a) :=
  cochainComodule (dN) (homComodule (exteriorPowerComodule (dT) r) X.coaction hB) hB a

set_option maxHeartbeats 1200000 in
/-- Restriction to compact and transverse arguments is equivariant on the filtration term. -/
theorem nilradicalMixedRestriction_atPoint (s : T →ₗ[ℂ] Q.u)
    (hs : ∀ t, (N).toSubmodule.mkQ (s t) = t) (a r : ℕ)
    (p : WithConv (B →ₐ[ℂ] ℂ)) {z : ((J).term (a + r)).V}
    (hz : z ∈ Q.nilradicalCochainFiltration hB X (a + r) r) :
    mixedCochainRestriction (N).incl.toLinearMap s a r
        (E (a + r) (atPoint p.ofConv ((J).term (a + r)).coaction z)) =
      atPoint p.ofConv (Q.gradedNilradicalCochainCoaction hB X hC a r)
        (mixedCochainRestriction (N).incl.toLinearMap s a r (E (a + r) z)) := by
  have he : E (a + r) (atPoint p.ofConv ((J).term (a + r)).coaction z) =
      atPoint p.ofConv (cochainComodule Q.radicalCoaction X.coaction hB (a + r))
        (E (a + r) z) :=
    (Q.nilradicalCochainEval_atPoint hB X p _ z).trans
      (cochainComodule_atPoint Q.radicalCoaction X.coaction hB p _ _).symm
  let F := mixedCochainRestriction (V := X.V) (N).incl.toLinearMap s a r
  refine (congrArg (fun f ↦ F f) he).trans ?_
  exact mixedCochainRestriction_atPoint (N).toSubmodule (N).incl.toLinearMap s
    Q.radicalCoaction (dN) (dT) X.coaction hB
    (transverseRadicalCoaction_projection Q hB hC) (Q.compactRadicalComodule_radical_inclusion hC hB)
    (fun x ↦ x.property) hs a r p (E (a + r) z) hz

local notation "S" => Q.nilradicalCochainFiltrationSubcomodule hB X hC
local notation "G" => Q.gradedNilradicalCochainCoaction hB X hC

set_option maxHeartbeats 1200000 in
/-- Mixed restriction as a rational map from a filtration term onto
the cochains of the corresponding graded term. -/
def nilradicalGradeProjection (s : T →ₗ[ℂ] Q.u)
    (hs : ∀ t, (N).toSubmodule.mkQ (s t) = t) (a r : ℕ) :
    letI := ((J).term (a + r)).coaction
    letI := (S (a + r) r).instComodule
    letI := G a r
    TauCeti.Comodule.Hom ℂ B (S (a + r) r) (Cochain N ((⋀[ℂ]^r T) →ₗ[ℂ] X.V) a) := by
  let _ := ((J).term (a + r)).coaction
  let _ := (S (a + r) r).instComodule
  let _ := G a r
  let f := mixedCochainRestriction (V := X.V) (N).incl.toLinearMap s a r
  let A := ((E (a + r)).toLinearMap.comp (S (a + r) r).carrier.subtype)
  refine ⟨f.comp A, ?_⟩
  apply colinear_of_algebraicPoints hB
  intro p z
  have e : atPoint p ((J).term (a + r)).coaction z.val =
      (atPoint p (S (a + r) r).instComodule z).val :=
    atPoint_natural p (S (a + r) r).carrier.subtype (S (a + r) r).subtype.map_coact z
  change f (E (a + r) (atPoint p (S (a + r) r).instComodule z).val) =
    atPoint p (G a r) (f (E (a + r) z.val))
  rw [← e]
  exact Q.nilradicalMixedRestriction_atPoint hB X hC s hs a r (toConv p) z.property

set_option maxHeartbeats 650000 in
theorem nilradicalGradeProjection_surjective (s : T →ₗ[ℂ] Q.u)
    (hs : ∀ t, (N).toSubmodule.mkQ (s t) = t) (a r : ℕ) :
    letI := ((J).term (a + r)).coaction
    letI := (S (a + r) r).instComodule
    letI := G a r
    Function.Surjective (Q.nilradicalGradeProjection hB X hC s hs a r) := by
  intro g
  obtain ⟨z, hz, hgz⟩ := Q.exists_nilradicalCochain_of_mixedRestriction hB X s hs a r g
  exact ⟨⟨z, hz⟩, hgz⟩

set_option maxHeartbeats 1000000 in
/-- The compact nilradical differential of the graded term is rational. -/
def gradedNilradicalDifferential (a r : ℕ) :
    letI := G a r; letI := G (a + 1) r
    TauCeti.Comodule.Hom ℂ B (Cochain N ((⋀[ℂ]^r T) →ₗ[ℂ] X.V) a)
      (Cochain N ((⋀[ℂ]^r T) →ₗ[ℂ] X.V) (a + 1)) := by
  let _ := G a r
  let _ := G (a + 1) r
  let c := homComodule (exteriorPowerComodule (dT) r) X.coaction hB
  let d := Q.compactRadicalCochainCoefficient X r
  let b := (LieAlgebra.ad ℂ N).toLinearMap
  refine ⟨differential d.toLinearMap b a, ?_⟩
  have hu : EnvelopingCoaction.PreservesBracket Q.radicalCoaction :=
    EnvelopingCoaction.preservesBracket_of_injective Q.radicalCoaction Q.ambientPair.adjoint
      Q.ambient_preservesBracket Q.u.incl Subtype.val_injective Q.radical_adjoint
  have hn : EnvelopingCoaction.PreservesBracket (dN) :=
    EnvelopingCoaction.preservesBracket_of_injective (dN) Q.radicalCoaction hu
      (N).incl Subtype.val_injective (Q.compactRadicalComodule_radical_inclusion hC hB)
  have hb (p : B →ₐ[ℂ] ℂ) (x y : Q.u) :
      atPoint p Q.radicalCoaction ⁅x, y⁆ = ⁅atPoint p Q.radicalCoaction x, atPoint p Q.radicalCoaction y⁆ := by
    simpa only [atPointLieEquiv_apply] using (atPointLieEquiv p Q.radicalCoaction hu).map_lie x y
  have hρ (p : B →ₐ[ℂ] ℂ) (x : Q.u) (v : X.V) :
      atPoint p X.coaction (X.action (Q.u.incl x) v) =
        X.action (Q.u.incl (atPoint p Q.radicalCoaction x)) (atPoint p X.coaction v) := by
    rw [X.atPoint_action]
    have e : atPoint p Q.ambientPair.adjoint (Q.u.incl x) =
        Q.u.incl (atPoint p Q.radicalCoaction x) :=
      atPoint_natural p Q.u.incl.toLinearMap Q.radical_adjoint x
    rw [e]
  exact cochainComodule_differential_colinear (dN) c hB d.toLinearMap b
    (fun x y ↦ (lie_skew y x).symm)
    (fun p x y ↦ by
      change atPoint p.ofConv (dN) ⁅x, y⁆ = ⁅atPoint p.ofConv (dN) x, atPoint p.ofConv (dN) y⁆
      simpa only [atPointLieEquiv_apply] using (atPointLieEquiv p.ofConv (dN) hn).map_lie x y)
    (mixedQuotientCochainAction_atPoint_covariant (N) (LieHom.id : N →ₗ⁅ℂ⁆ N)
      Q.radicalCoaction (dN) (dT) (transverseRadicalCoaction_projection Q hB hC)
      (Q.compactRadicalComodule_radical_inclusion hC hB) hb X.coaction hB
      (X.action.comp Q.u.incl) hρ r) a

end Graded

end ClassicalFPP.ProperThetaStableParabolic
