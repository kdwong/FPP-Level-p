import ClassicalFPP.CompactHighestWeightExtension
import ClassicalFPP.NilradicalTopDeterminantEvaluation
import ClassicalFPP.NoncompactDeterminantHighestWeight
import ClassicalFPP.CompactParabolicRadicalProjection
import ClassicalFPP.CompactParabolicHighestWeight
import ClassicalFPP.CompactTypeDescent

noncomputable section

set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

open CategoryTheory TauCeti.Comodule ClassicalFPP.GKModule ClassicalFPP.RationalComodule
open ClassicalFPP.LieCochain Langlands.RealCoveringGroups
open scoped TensorProduct

namespace ClassicalFPP.BottomLayerCartan

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} {Q : ProperThetaStableParabolic P B}
  {D : CompactWeightData P} (C : BottomLayerCartan D Q) (M : GKModule.{u} P.pairCoordinates)

local notation "A" => ℂ ⊗[ℝ] A₀
local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "N" => P.k.comap Q.u.incl
local notation "R" => Q.noncompactRadicalDegree
local notation "Y" => GKModule.restrictCompact Q.compactPairRestriction M
local notation "Xₖ" => (restrictLieFunctor P.k.incl
  (P.compactLiePair_inclusion C.ambientPoints)
  (P.compactLiePair_adjoint C.ambientPoints)).obj M
local notation "χ" => Q.noncompactDeterminantCharacter C.ambientPoints C.leviPoints

private local instance compactCartanFinite : FiniteDimensional ℂ Q.C.h :=
  Module.Finite.of_injective (Q.C.h.incl.toLinearMap : Q.C.h →ₗ[ℂ] 𝔤) Subtype.val_injective

private local instance nilradicalFinite : FiniteDimensional ℂ Q.u :=
  Module.Finite.of_injective (Q.u.incl.toLinearMap : Q.u →ₗ[ℂ] 𝔤) Subtype.val_injective

/-- A highest compact Levi vector annihilated by the compact nilradical
satisfies the full compact highest-weight equations. -/
theorem compactHighestVector_of_leviMap_annihilated_pair
    (τ : LeviCompactType B) (μ : C.Weight)
    (f : letI := τ.action; letI := (Y).coaction; Hom ℂ B (Fin τ.dim → ℂ) (Y).V)
    (v : Fin τ.dim → ℂ)
    (hcart : letI := τ.action; ∀ H : D.h,
      lieAction (B := B) (Fin τ.dim → ℂ) (C.tangent H) v = μ H • v)
    (hpos : letI := τ.action; ∀ D' : AlgebraicGroupLieAlgebra ℂ B,
      Q.ambientPair.inclusion D' ∈
        (positiveRootSubalgebra D.h D.positiveElement).map P.k.incl →
      lieAction (B := B) (Fin τ.dim → ℂ) D' v = 0)
    (hN : ∀ x : N, M.action (Q.u.incl x) (f v) = 0) :
    C.IsCompactHighestVector (Xₖ) μ (f v) := by
  letI := τ.action
  letI := (Y).coaction
  have hact (D' : AlgebraicGroupLieAlgebra ℂ B) :
      M.action (Q.ambientPair.inclusion D') (f v) =
        f (lieAction (B := B) (Fin τ.dim → ℂ) D' v) :=
    (LinearMap.congr_fun ((Y).differential D') (f v)).trans (differential_natural D' f v)
  constructor
  · intro H
    have h := (DFunLike.congr_fun Q.levi_inclusion (C.tangent H)).symm.trans (C.tangent_eq H)
    change M.action ((H : P.k) : 𝔤) (f v) = _
    rw [← h, hact, hcart, map_smul]
  · intro z
    let zq : Q.q.comap P.k.incl := LieSubalgebra.inclusion C.compactPositive_le_parabolic z
    let zL := Q.compactParabolicProjection zq
    let zn := Q.compactParabolicRadicalPart zq
    have hzL : (zL : P.k) ∈ Q.compactLeviTangent C.ambientPoints := by
      change (zL : P.k) ∈ (Q.compactLeviTangent C.ambientPoints).toSubmodule
      rw [Q.compactLeviTangent_toSubmodule]
      exact zL.property
    obtain ⟨D', hD'⟩ := hzL
    have he : Q.ambientPair.inclusion D' = ((zL : P.k) : 𝔤) :=
      (DFunLike.congr_fun (Q.compactLieAtLeviGroup_inclusion C.ambientPoints) D').symm.trans
        (congrArg P.k.incl hD')
    have hzpos : Q.ambientPair.inclusion D' ∈
        (positiveRootSubalgebra D.h D.positiveElement).map P.k.incl :=
      ⟨(zL : P.k), C.projection_preserves_compactPositive z, he.symm⟩
    have hz : ((z : P.k) : 𝔤) = Q.ambientPair.inclusion D' + Q.u.incl zn := by
      rw [he]
      change ((z : P.k) : 𝔤) = ((zL : P.k) : 𝔤) +
        (((z : P.k) : 𝔤) - ((zL : P.k) : 𝔤))
      abel
    change M.action ((z : P.k) : 𝔤) (f v) = 0
    rw [hz, map_add]
    change M.action (Q.ambientPair.inclusion D') (f v) + M.action (Q.u.incl zn) (f v) = 0
    rw [hact, hpos D' hzpos, map_zero, hN]
    change (0 : M.V) + 0 = 0
    exact zero_add 0

theorem eval_injective_of_simple
    {B V W : Type*} [CommRing B] [HopfAlgebra ℂ B]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (c : TauCeti.Comodule ℂ B V) (d : TauCeti.Comodule ℂ B W)
    (hs : letI := c; ∀ S : TauCeti.Subcomodule ℂ B V, S = ⊥ ∨ S = ⊤)
    (v : V) (hv : v ≠ 0) :
    letI := c; letI := d
    Function.Injective (fun f : Hom ℂ B V W ↦ f v) := by
  letI := c
  letI := d
  intro f g h
  change f v = g v at h
  by_contra hfg
  let k : Hom ℂ B V W := f + (-1 : ℂ) • g
  have hf : k.toLinearMap ≠ 0 := by
    intro hz
    apply hfg
    apply Hom.ext
    intro x
    have he := LinearMap.congr_fun hz x
    change f x + (-1 : ℂ) • g x = 0 at he
    rw [neg_one_smul] at he
    exact sub_eq_zero.mp (by simpa only [sub_eq_add_neg] using he)
  have hi := simple_hom_injective c d hs k hf
  apply hv
  apply hi
  rw [map_zero]
  change f v + (-1 : ℂ) • g v = 0
  rw [h, neg_one_smul, add_neg_cancel]

/-- The compact highest-vector subspace of the given weight. -/
def compactHighestVectorSpacePair (μ : C.Weight) : Submodule ℂ M.V where
  carrier := {w | C.IsCompactHighestVector (Xₖ) μ w}
  zero_mem' := ⟨fun a ↦ ((Xₖ).action (a : P.k)).map_zero.trans (smul_zero _).symm,
    fun z ↦ ((Xₖ).action (z : P.k)).map_zero⟩
  add_mem' := by
    intro x y hx hy
    constructor
    · intro a
      change M.action ((a : P.k) : 𝔤) (x + y) = μ a • (x + y)
      exact ((M.action ((a : P.k) : 𝔤)).map_add x y).trans
        ((congrArg₂ (fun v w : M.V ↦ v + w) (hx.1 a) (hy.1 a)).trans
          (smul_add (μ a) x y).symm)
    · intro z
      change M.action ((z : P.k) : 𝔤) (x + y) = 0
      exact ((M.action ((z : P.k) : 𝔤)).map_add x y).trans
        ((congrArg₂ (fun v w : M.V ↦ v + w) (hx.2 z) (hy.2 z)).trans (zero_add 0))
  smul_mem' := by
    intro a x hx
    constructor
    · intro b
      change M.action ((b : P.k) : 𝔤) (a • x) = μ b • (a • x)
      exact ((M.action ((b : P.k) : 𝔤)).map_smul a x).trans
        ((congrArg (fun v : M.V ↦ a • v) (hx.1 b)).trans (smul_comm a (μ b) x))
    · intro z
      change M.action ((z : P.k) : 𝔤) (a • x) = 0
      exact ((M.action ((z : P.k) : 𝔤)).map_smul a x).trans
        ((congrArg (fun v : M.V ↦ a • v) (hx.2 z)).trans (smul_zero a))

/-- Evaluation at a highest vector identifies the compact multiplicity
space with the subspace of compact highest vectors of its weight. -/
def compactMultiplicityHighestVectorEquiv_pair (hred : IsLinearlyReductive.{u} A)
    (δ : CompactType A₀) (μ : C.Weight)
    (v : (P.compactTypePairLift C.ambientPoints δ).V) (hv : v ≠ 0)
    (hvμ : C.IsCompactHighestVector (P.compactTypePairLift C.ambientPoints δ) μ v) :
    (P.compactTypePairLift C.ambientPoints δ ⟶ (Xₖ)) ≃ₗ[ℂ] C.compactHighestVectorSpacePair M μ := by
  let T := P.compactTypePairLift C.ambientPoints δ
  let E := C.compactHighestVectorSpacePair M μ
  let e : ULift.{u} (Fin δ.dim → ℂ) ≃ₗ[ℂ] (Fin δ.dim → ℂ) := ULift.moduleEquiv
  letI : FiniteDimensional ℂ T.V := Module.Finite.equiv e.symm
  letI := T.coaction
  letI := (Xₖ).coaction
  let F : (T ⟶ (Xₖ)) →ₗ[ℂ] E :=
    { toFun := fun f ↦ ⟨linearMap f v, C.compactHighestVector_map f hvμ⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  refine LinearEquiv.ofBijective F ⟨?_, ?_⟩
  · intro f g h
    let T' := P.compactTypePairLift C.ambientPoints δ
    have hsimple (S : TauCeti.Subcomodule ℂ A T'.V) : S = ⊥ ∨ S = ⊤ :=
      (P.compactTypePairLift_irreducible C.ambientPoints δ).2 S
        ((T'.stableSubmoduleOfFullCompact (P.compactLiePair_full C.ambientPoints) S).stable)
    let f₀ : Hom ℂ A T.V (Xₖ).V := toComoduleHom (morphism_intertwines f)
    let g₀ : Hom ℂ A T.V (Xₖ).V := toComoduleHom (morphism_intertwines g)
    have hval : f₀ v = g₀ v := congrArg Subtype.val h
    have heq : f₀ = g₀ :=
      (eval_injective_of_simple T.coaction (Xₖ).coaction hsimple v hv) hval
    apply GKModule.hom_ext
    exact congrArg Hom.toLinearMap heq
  · intro w
    obtain ⟨f, hf⟩ := C.exists_compactMorphism_of_highestVector hred
      (P.compactTypePairLift_irreducible C.ambientPoints δ) μ hv hvμ (Xₖ) w.val w.property
    exact ⟨f, Subtype.ext hf⟩

/-- Evaluation on a highest vector and a nonzero determinant vector
embeds the filtered multiplicity cocycles into the ambient highest-vector
space of the shifted weight. -/
theorem exists_compactHighestVectorMap_of_topNilradicalCycles_pair_with_evaluation
    (τ : LeviCompactType B) (ξ : C.Weight) (hτ : C.IsLeviHighestWeight τ ξ) :
    letI := τ.action
    let F := Q.nilradicalMultiplicityFiltration (A₀ := A₀) (B := B) (g₀ := g₀) (P := P) C.leviPoints (Y) (U := Fin τ.dim → ℂ)
    let d := Q.nilradicalMultiplicityDifferential (A₀ := A₀) (B := B) (g₀ := g₀) (P := P) C.leviPoints (Y) (U := Fin τ.dim → ℂ)
    ∃ (v : Fin τ.dim → ℂ) (t : ⋀[ℂ]^R (Q.u ⧸ (N).toSubmodule))
      (f : ↥(F (0 + R) R ⊓ LinearMap.ker (d (0 + R))) →ₗ[ℂ]
        C.compactHighestVectorSpacePair M (ξ + C.noncompactShift)),
      Function.Injective f ∧ ∀ z, (f z : M.V) =
        mixedCochainRestriction (N).incl.toLinearMap Q.transverseRadicalSection 0 R
          (Q.nilradicalCochainEval (A₀ := A₀) (B := B) (g₀ := g₀) (P := P) C.leviPoints (Y) (0 + R) (z.val v)) 0 t := by
  trace "top nilradical highest vectors: entered proof"
  letI := τ.action
  let J := Q.nilradicalComplexAtLevi C.leviPoints (Y)
  let F := Q.nilradicalMultiplicityFiltration (A₀ := A₀) (B := B) (g₀ := g₀) (P := P) C.leviPoints (Y) (U := Fin τ.dim → ℂ)
  let d := Q.nilradicalMultiplicityDifferential (A₀ := A₀) (B := B) (g₀ := g₀) (P := P) C.leviPoints (Y) (U := Fin τ.dim → ℂ)
  let T := Q.u ⧸ (N).toSubmodule
  let L := ⋀[ℂ]^R T
  let G := Cochain N (L →ₗ[ℂ] (Y).V) 0
  letI := (J.term (0 + R)).coaction
  let S := Q.nilradicalCochainFiltrationSubcomodule C.leviPoints (Y) C.ambientPoints (0 + R) R
  letI := S.instComodule
  letI := Q.gradedNilradicalCochainCoaction C.leviPoints (Y) C.ambientPoints 0 R
  let π := Q.nilradicalGradeProjection C.leviPoints (Y) C.ambientPoints Q.transverseRadicalSection
    Q.transverseRadicalSection_mkQ 0 R
  trace "top nilradical highest vectors: grade projection defined"
  have hπ : Function.Injective π := by
    set_option backward.isDefEq.respectTransparency true in
      exact (Q.topNilradicalGradeProjection_bijective (A₀ := A₀) (B := B)
        (g₀ := g₀) (P := P) C.ambientPoints C.leviPoints (Y)).1
  trace "top nilradical highest vectors: grade projection injective"
  let Z : Submodule ℂ (Hom ℂ B (Fin τ.dim → ℂ) (J.term (0 + R)).V) :=
    F (0 + R) R ⊓ LinearMap.ker (d (0 + R))
  trace "top nilradical highest vectors: filtered multiplicity cycles"
  have hS : S.toSubmodule =
      Q.nilradicalCochainFiltration C.leviPoints (Y) (0 + R) R := rfl
  have hmem (x : Z) (v : Fin τ.dim → ℂ) : x.val v ∈ S :=
    (congrArg (fun D₀ : Submodule ℂ (J.term (0 + R)).V ↦ x.val v ∈ D₀) hS).mpr
      (x.property.1 v)
  trace "top nilradical highest vectors: filtration membership"
  let lift : Z →ₗ[ℂ] Hom ℂ B (Fin τ.dim → ℂ) S :=
    { toFun := fun x ↦ x.val.codRestrict S (hmem x)
      map_add' := fun _ _ ↦ Hom.ext fun _ ↦ Subtype.ext rfl
      map_smul' := fun _ _ ↦ Hom.ext fun _ ↦ Subtype.ext rfl }
  trace "top nilradical highest vectors: multiplicity lift"
  let proj : Z →ₗ[ℂ] Hom ℂ B (Fin τ.dim → ℂ) G :=
    (RationalComodule.postcompose (U := Fin τ.dim → ℂ) π).comp lift
  trace "top nilradical highest vectors: multiplicity projection"
  have hinj : Function.Injective proj := by
    intro f g he
    apply Subtype.ext
    apply Hom.ext
    intro v
    exact congrArg Subtype.val (hπ (DFunLike.congr_fun he v))
  trace "top nilradical highest vectors: projection injectivity"
  letI : FiniteDimensional ℂ L := Module.Finite.of_basis ((Module.finBasis ℂ T).exteriorPower R)
  have hL : Module.finrank ℂ L = 1 := by
    rw [exteriorPower.finrank_eq, Q.transverseRadical_finrank, Nat.choose_self]
  let e := LinearEquiv.ofFinrankEq L ℂ (hL.trans (Module.finrank_self ℂ).symm)
  let t := e.symm 1
  have ht : t ≠ 0 := fun h ↦ one_ne_zero (e.symm.injective (h.trans e.symm.map_zero.symm))
  trace "top nilradical highest vectors: determinant line"
  let τ' := SectionFour.characterTwistLeviType (χ) τ
  have hτ' : C.IsLeviHighestWeight τ' (ξ + C.noncompactShift) :=
    (Q.noncompactDeterminantTwist_highestWeight_iff C τ ξ).mpr hτ
  obtain ⟨v, hv, hcart, hpos⟩ := hτ'
  letI := τ'.action
  letI := (Y).coaction
  trace "top nilradical highest vectors: shifted highest vector"
  let E := Q.topNilradicalDeterminantEvaluation C.ambientPoints C.leviPoints (Y) τ.action t
  have hE := Q.topNilradicalDeterminantEvaluation_injective C.ambientPoints C.leviPoints
    (Y) τ.action t ht
  let j := E.comp proj
  have hj : Function.Injective j := hE.comp hinj
  trace "top nilradical highest vectors: determinant evaluation"
  have hn (f : Z) (x : N) : M.action (Q.u.incl x) (j f v) = 0 := by
    have hcycle : J.d (0 + R) (f.val v) = 0 := DFunLike.congr_fun f.property.2 v
    exact (Q.topNilradicalCycle_iff C.leviPoints (Y) (f.val v) (f.property.1 v)).mp
      hcycle x t
  trace "top nilradical highest vectors: annihilation equations"
  refine ⟨v, t, {
    toFun := fun f ↦ ⟨j f v, C.compactHighestVector_of_leviMap_annihilated_pair M τ'
      (ξ + C.noncompactShift) (j f) v hcart hpos (hn f)⟩
    map_add' := fun f g ↦ Subtype.ext (DFunLike.congr_fun (j.map_add f g) v)
    map_smul' := fun a f ↦ Subtype.ext (DFunLike.congr_fun (j.map_smul a f) v)
  }, ?_, fun _ ↦ rfl⟩
  trace "top nilradical highest vectors: final injectivity"
  intro f g h
  exact hj (eval_injective_of_simple τ'.action (Y).coaction τ'.simple.2 v hv
    (congrArg Subtype.val h))

/-- Evaluation embeds the filtered multiplicity cocycles into the
ambient highest-vector space of the shifted weight. -/
theorem exists_compactHighestVectorMap_of_topNilradicalCycles_pair
    (τ : LeviCompactType B) (ξ : C.Weight) (hτ : C.IsLeviHighestWeight τ ξ) :
    letI := τ.action
    let F := Q.nilradicalMultiplicityFiltration (A₀ := A₀) (B := B) (g₀ := g₀) (P := P) C.leviPoints (Y) (U := Fin τ.dim → ℂ)
    let d := Q.nilradicalMultiplicityDifferential (A₀ := A₀) (B := B) (g₀ := g₀) (P := P) C.leviPoints (Y) (U := Fin τ.dim → ℂ)
    ∃ f : ↥(F (0 + R) R ⊓ LinearMap.ker (d (0 + R))) →ₗ[ℂ]
      C.compactHighestVectorSpacePair M (ξ + C.noncompactShift), Function.Injective f := by
  trace "top nilradical highest vectors: forget evaluation"
  obtain ⟨_, _, f, hf, _⟩ :=
    C.exists_compactHighestVectorMap_of_topNilradicalCycles_pair_with_evaluation M τ ξ hτ
  exact ⟨f, hf⟩


variable {V : Type u} [AddCommGroup V] [Module ℂ V] (X : HarishChandraAction P V)

abbrev compactHighestVector_of_leviMap_annihilated :=
  C.compactHighestVector_of_leviMap_annihilated_pair X.toGKModule

abbrev compactHighestVectorSpace := C.compactHighestVectorSpacePair X.toGKModule

abbrev compactMultiplicityHighestVectorEquiv :=
  C.compactMultiplicityHighestVectorEquiv_pair X.toGKModule

abbrev exists_compactHighestVectorMap_of_topNilradicalCycles_with_evaluation :=
  C.exists_compactHighestVectorMap_of_topNilradicalCycles_pair_with_evaluation X.toGKModule

abbrev exists_compactHighestVectorMap_of_topNilradicalCycles :=
  C.exists_compactHighestVectorMap_of_topNilradicalCycles_pair X.toGKModule
end ClassicalFPP.BottomLayerCartan
