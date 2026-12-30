import ClassicalFPP.AlgebraicKnappStein
import ClassicalFPP.SectionThreeForwardWallComposition
import ClassicalFPP.SelectedDetectingDimension
import ClassicalFPP.SeparatingPointRestriction

noncomputable section

open CategoryTheory Representation TauCeti.Comodule
open ClassicalFPP.RationalComodule

set_option autoImplicit false

namespace ClassicalFPP.AlgebraicKnappSteinFamily

universe u

variable {A g : Type*} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
    {P : GKCoordinates A g} [P.Presentation] {Λ ι : Type*} {S : Λ → ι → Representations.{u} P}

private def compactEquivOfPairIso {K : Type*} [Group K]
    (κ : K →* WithConv (A →ₐ[ℂ] ℂ))
    {X Y : Representations.{u} P} (E : X ≅ Y) :
    Representation.Equiv ((pointRepresentation X.coaction).comp κ)
      ((pointRepresentation Y.coaction).comp κ) := by
  let f := Representations.restrictMorphism κ E.hom
  let f' := Representations.restrictMorphism κ E.inv
  have hleft (x : X.V) : f' (f x) = x := by
    have h := congrArg (fun u ↦ Representations.restrictMorphism κ u) E.hom_inv_id
    rw [Representations.restrictMorphism_comp, Representations.restrictMorphism_id] at h
    exact DFunLike.congr_fun h x
  have hright (y : Y.V) : f (f' y) = y := by
    have h := congrArg (fun u ↦ Representations.restrictMorphism κ u) E.inv_hom_id
    rw [Representations.restrictMorphism_comp, Representations.restrictMorphism_id] at h
    exact DFunLike.congr_fun h y
  exact Representation.Equiv.mk
    { f.toLinearMap with invFun := f', left_inv := hleft, right_inv := hright }
    f.isIntertwining'

/-- Restricting to a separating family of compact points preserves
injectivity of an operator on a specified compact multiplicity. -/
theorem compactMultiplicity_injective_of_all_points
    {K U : Type*} [Group K] [AddCommGroup U] [Module ℂ U]
    (κ : K →* WithConv (A →ₐ[ℂ] ℂ)) (hκ : SeparatingPointFamily (fun k ↦ (κ k).ofConv))
    (τ : TauCeti.Comodule ℂ A U) {X Y : Representations.{u} P} (f : X ⟶ Y)
    (hf : Function.Injective (IntertwiningMap.llcomp (pointRepresentation τ)
      (pointRepresentation X.coaction) (pointRepresentation Y.coaction)
      (Representations.restrictMorphism (MonoidHom.id _) f))) :
    Function.Injective (Representations.compactMultiplicityMap κ ((pointRepresentation τ).comp κ) f) := by
  let e := (restrictionHomEquiv κ hκ τ X.coaction).symm.trans
    (pointHomEquiv (fun a b hab ↦ hκ a b (fun k ↦ hab (κ k).ofConv)) τ X.coaction)
  intro x y h
  apply e.injective
  apply hf
  ext v
  exact DFunLike.congr_fun h v

/-- Pulling back both compact realizations identifies the two ranges
on the specified compact multiplicity spaces. -/
def compactMultiplicity_rangeEquiv_of_compact_conjugation
    {K U : Type*} [Group K] [AddCommGroup U] [Module ℂ U]
    (κ : K →* WithConv (A →ₐ[ℂ] ℂ)) (τ : Representation ℂ K U)
    {X X' Y Y' : Representations.{u} P} (b : X ⟶ Y) (b' : X' ⟶ Y')
    (e : Representation.Equiv ((pointRepresentation X.coaction).comp κ)
      ((pointRepresentation X'.coaction).comp κ))
    (f : Representation.Equiv ((pointRepresentation Y.coaction).comp κ)
      ((pointRepresentation Y'.coaction).comp κ))
    (h : ∀ x, Representations.linearMap b' (e x) = f (Representations.linearMap b x)) :
    (Representations.compactMultiplicityMap κ τ b).range ≃ₗ[ℂ]
      (Representations.compactMultiplicityMap κ τ b').range := by
  let E := multiplicityPostEquiv τ e
  let F := multiplicityPostEquiv τ f
  let B := Representations.compactMultiplicityMap κ τ b
  let B' := Representations.compactMultiplicityMap κ τ b'
  have hc (m : τ.IntertwiningMap ((pointRepresentation X.coaction).comp κ)) :
      B' (E m) = F (B m) := by
    ext u
    exact h (m u)
  have hr : B.range.map F.toLinearMap = B'.range := by
    ext z
    constructor
    · rintro ⟨_, ⟨m, rfl⟩, rfl⟩
      exact ⟨E m, hc m⟩
    · rintro ⟨m, rfl⟩
      refine ⟨B (E.symm m), ⟨E.symm m, rfl⟩, ?_⟩
      change F (B (E.symm m)) = B' m
      exact (hc (E.symm m)).symm.trans (congrArg B' (E.apply_symm_apply m))
  exact (Submodule.equivMapOfInjective F.toLinearMap F.injective B.range).trans
    (LinearEquiv.ofEq _ _ hr)

/-- A constant compact realization of the first factor gives a
constant rank on each compact multiplicity space. -/
theorem compactMultiplicity_rank_eq_of_compact_conjugation
    {K U : Type*} [Group K] [AddCommGroup U] [Module ℂ U]
    (κ : K →* WithConv (A →ₐ[ℂ] ℂ)) (τ : Representation ℂ K U)
    {X X' Y Y' : Representations.{u} P} (b : X ⟶ Y) (b' : X' ⟶ Y')
    (e : Representation.Equiv ((pointRepresentation X.coaction).comp κ)
      ((pointRepresentation X'.coaction).comp κ))
    (f : Representation.Equiv ((pointRepresentation Y.coaction).comp κ)
      ((pointRepresentation Y'.coaction).comp κ))
    (h : ∀ x, Representations.linearMap b' (e x) = f (Representations.linearMap b x)) :
    Module.finrank ℂ (Representations.compactMultiplicityMap κ τ b').range =
      Module.finrank ℂ (Representations.compactMultiplicityMap κ τ b).range :=
  (compactMultiplicity_rangeEquiv_of_compact_conjugation κ τ b b' e f h).finrank_eq.symm

/-- On a sequence of associated parabolics the regular forward
Knapp–Stein operator is injective on a compact multiplicity whenever
each successive regular operator is injective there. -/
theorem compactMultiplicity_injective_of_adjacent
    (F : AlgebraicKnappSteinFamily S) (z : Λ)
    {K W : Type*} [Group K] [AddCommGroup W] [Module ℂ W]
    (κ : K →* WithConv (A →ₐ[ℂ] ℂ)) (τ : Representation ℂ K W)
    (n : ℕ) (i : Fin (n + 1) → ι)
    (hreg : ∀ j k, j ≤ k → F.regular z (i j) (i k))
    (hinj : ∀ j : Fin n, Function.Injective
      (Representations.compactMultiplicityMap κ τ
        (F.operator z (i j.castSucc) (i j.succ) (hreg _ _ (Nat.le_succ j.val))))) :
    Function.Injective (Representations.compactMultiplicityMap κ τ
      (F.operator z (i 0) (i (Fin.last n)) (hreg _ _ (Fin.zero_le _)))) := by
  let A (j k : Fin (n + 1)) (hjk : j ≤ k) :=
    Representations.compactMultiplicityMap κ τ (F.operator z (i j) (i k) (hreg j k hjk))
  change Function.Injective (A 0 (Fin.last n) (Fin.zero_le _))
  apply SectionThree.multiplicityFactor_injective_of_forward_cocycle n A
  · intro j
    dsimp only [A]
    rw [show hreg j j le_rfl = F.diagonal z (i j) from Subsingleton.elim _ _, F.identity]
    apply LinearMap.ext
    intro f
    apply IntertwiningMap.ext
    apply LinearMap.ext
    intro v
    rfl
  · intro j k l hjk hkl
    dsimp only [A]
    rw [F.cocycle z (i j) (i k) (i l) (hreg j k hjk) (hreg k l hkl),
      Representations.compactMultiplicityMap_comp]
  · exact hinj

/-- The detecting isotypic dimension of a specified Langlands quotient
is determined by the original-to-intermediate operator. The forward
operators act on the full detecting multiplicity spaces. -/
theorem selected_detectingDimension_of_adjacent
    (F : AlgebraicKnappSteinFamily S) (z : Λ)
    {K W : Type*} [Group K] [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (κ : K →* WithConv (A →ₐ[ℂ] ℂ)) (τ : Representation ℂ K W) [IsIrreducible τ]
    (o : ι) (n : ℕ) (i : Fin (n + 1) → ι)
    [IsSemisimpleRepresentation ((pointRepresentation (S z o).coaction).comp κ)]
    [FiniteDimensional ℂ (τ.IntertwiningMap ((pointRepresentation (S z o).coaction).comp κ))]
    (hfront : F.regular z o (i 0)) (hlong : F.regular z o (i (Fin.last n)))
    (hreg : ∀ j k, j ≤ k → F.regular z (i j) (i k))
    (hinj : ∀ j : Fin n, Function.Injective
      (Representations.compactMultiplicityMap κ τ
        (F.operator z (i j.castSucc) (i j.succ) (hreg _ _ (Nat.le_succ j.val)))))
    (J : Representations.{u} P) (hJ : F.HasLanglandsImage z o (i (Fin.last n)) hlong J) :
    let η := (pointRepresentation J.coaction).comp κ
    FiniteDimensional ℂ (isotypic τ η) ∧
      Module.finrank ℂ (isotypic τ η) =
        Module.finrank ℂ
          (Representations.compactMultiplicityMap κ τ (F.operator z o (i 0) hfront)).range *
          Module.finrank ℂ W := by
  obtain ⟨E⟩ := hJ
  let a := F.operator z o (i (Fin.last n)) hlong
  let b := F.operator z o (i 0) hfront
  let c := F.operator z (i 0) (i (Fin.last n)) (hreg _ _ (Fin.zero_le _))
  have hc := F.compactMultiplicity_injective_of_adjacent z κ τ n i hreg hinj
  let e := (Representations.intertwinerImageRestrictEquiv κ a).trans (compactEquivOfPairIso κ E)
  refine selected_detecting_dimension_of_factorization τ
    (Representations.restrictMorphism κ a) (Representations.restrictMorphism κ b)
    (Representations.restrictMorphism κ c) e ?_ hc.injOn
  rw [show a = b ≫ c from F.cocycle z o (i 0) (i (Fin.last n)) hfront _ hlong,
    Representations.restrictMorphism_comp]

/-- The full detecting multiplicity of the long image is linearly
isomorphic to the range of the first factor. No finiteness of the
ambient standard module is needed for the comparison. -/
def selected_detectingMultiplicityEquiv_of_adjacent
    (F : AlgebraicKnappSteinFamily S) (z : Λ)
    {K W : Type*} [Group K] [AddCommGroup W] [Module ℂ W]
    (κ : K →* WithConv (A →ₐ[ℂ] ℂ)) (τ : Representation ℂ K W)
    (o : ι) (n : ℕ) (i : Fin (n + 1) → ι)
    [IsSemisimpleRepresentation ((pointRepresentation (S z o).coaction).comp κ)]
    (hfront : F.regular z o (i 0)) (hlong : F.regular z o (i (Fin.last n)))
    (hreg : ∀ j k, j ≤ k → F.regular z (i j) (i k))
    (hinj : ∀ j : Fin n, Function.Injective
      (Representations.compactMultiplicityMap κ τ
        (F.operator z (i j.castSucc) (i j.succ) (hreg _ _ (Nat.le_succ j.val)))))
    (J : Representations.{u} P) (hJ : F.HasLanglandsImage z o (i (Fin.last n)) hlong J) :
    (τ.IntertwiningMap ((pointRepresentation J.coaction).comp κ)) ≃ₗ[ℂ]
      (Representations.compactMultiplicityMap κ τ (F.operator z o (i 0) hfront)).range := by
  let E := Classical.choice hJ
  let a := F.operator z o (i (Fin.last n)) hlong
  let b := F.operator z o (i 0) hfront
  let c := F.operator z (i 0) (i (Fin.last n)) (hreg _ _ (Fin.zero_le _))
  let M := Representations.compactMultiplicityMap κ τ a
  let M₁ := Representations.compactMultiplicityMap κ τ b
  let M₂ := Representations.compactMultiplicityMap κ τ c
  have ha : M = M₂.comp M₁ := by
    change Representations.compactMultiplicityMap κ τ a = _
    rw [show a = b ≫ c from F.cocycle z o (i 0) (i (Fin.last n)) hfront _ hlong]
    ext f x
    rfl
  let e := (Representations.intertwinerImageRestrictEquiv κ a).trans (compactEquivOfPairIso κ E)
  let f := selectedImageMultiplicityEquiv τ (Representations.restrictMorphism κ a) e
  refine f.trans (sortedFactorizationRangeEquiv M M₁ M₂ (LinearEquiv.refl ℂ _)
    (LinearEquiv.refl ℂ _) ?_ ?_).symm
  · simpa only [LinearEquiv.refl_toLinearMap, LinearMap.id_comp, LinearMap.comp_id] using ha
  · exact (F.compactMultiplicity_injective_of_adjacent z κ τ n i hreg hinj).injOn

end ClassicalFPP.AlgebraicKnappSteinFamily
