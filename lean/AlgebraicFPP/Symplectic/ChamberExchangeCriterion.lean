import SharedGK.Modules.Basic
import ClassicalFPP.SectionFiveQuaternionicReturnCoefficient
import ClassicalFPP.SectionFiveQuaternionicTraceEigen

/-! Detection of a kernel by the bottom row and by the reverse
coefficient of the additional row. -/

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped TensorProduct DirectSum BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 4096
set_option cleanup.letToHave false

namespace ClassicalFPP.SectionFive.Chamber
attribute [local instance] LieRing.ofAssociativeRing

private local instance comparisonFibreGroup (ν : Weight 2) :
    AddCommGroup (⨂[ℂ] i : Fin 2, Sym[ℂ]^(ν i) (ℂ × ℂ)) :=
  Module.addCommMonoidToAddCommGroup ℂ

local notation "G₂" => ⨁ _ : Fin 2, LieAlgebra.SpecialLinear.sl (Fin 2) ℂ
local notation "p₂" => exchangeNoncompact (Fin 2)
local notation "W₂" ν:max => ⨂[ℂ] i : Fin 2, Sym[ℂ]^(ν i) (ℂ × ℂ)

variable {V Z : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup Z] [Module ℂ Z]
  (ν : Weight 2) (π : Equiv.Perm (Fin 2))
  (ρ : exchangeLie → Module.End ℂ V) (K : V → Prop)
  (Ev : V →ₗ[ℂ] Z) (project : Z →ₗ[ℂ] W₂ ν) (H : Module.End ℂ Z) (d : ℂ)

/-- At the bottom row, a vector in the kernel with a prescribed highest
coefficient has zero evaluation. The action on the source is reordered
by the permutation of the two lines. -/
def BottomCoefficientVanishes : Prop :=
  ∀ {U : Type} [AddCommGroup U] [Module ℂ U] [Module.Finite ℂ U]
    [LieRingModule exchangeLie U] [LieModule ℂ exchangeLie U]
    [LieModule.IsIrreducible ℂ exchangeLie U]
    (v : U), v ≠ 0 →
    (∀ x y : ℂ, ⁅exchangeH x y, v⁆ =
      ((max (ν 0) (ν 1) : ℕ) * (x : ℂ) + (min (ν 0) (ν 1) : ℕ) * (y : ℂ)) • v) →
    ⁅exchangeE 0, v⁆ = 0 → ⁅exchangeE 1, v⁆ = 0 →
    letI : LieRingModule G₂ U := LieRingModule.compLieHom U (exchangeIndependentModuleAction U)
    letI : LieModule ℂ G₂ U := LieModule.compLieHom U (exchangeIndependentModuleAction U)
    letI : LieRingModule G₂ (W₂ ν) := LieRingModule.compLieHom _ (quaternionicSymmetricTensorLieAction ν)
    letI : LieModule ℂ G₂ (W₂ ν) := LieModule.compLieHom _ (quaternionicSymmetricTensorLieAction ν)
    ∀ (Φ : U →ₗ⁅ℂ,G₂⁆ (W₂ ν)), Φ ≠ 0 →
      ∀ (g : U →ₗ[ℂ] V),
        (∀ u, Φ u = project (Ev (g u))) →
        (∀ X u, ρ X (g u) = g ⁅(symplecticCoordinateLieEquiv π).symm X,u⁆) →
        (∀ u, H (Ev (g u)) = d • Ev (g u)) →
        (∀ u, K (g u)) → ∀ u, Ev (g u) = 0

set_option maxHeartbeats 2400000 in
/-- A nonzero projection to the two selected factors rules out an
exchange kernel whenever the return coefficient is nonzero. -/
theorem exchange_no_kernel
    (hvan : BottomCoefficientVanishes ν π ρ K Ev project H d)
    {T : Type} [AddCommGroup T] [Module ℂ T] [Module.Finite ℂ T] [Nontrivial T]
    [LieRingModule exchangeLie T] [LieModule ℂ exchangeLie T]
    [LieModule.IsIrreducible ℂ exchangeLie T]
    (θ : Weight 2) (j : T →ₗ[ℂ] V) (L : (p₂ ⊗[ℂ] T) →ₗ[ℂ] V)
    (scalar cBottom : ℂ)
    (hshape : ¬(θ 0 = max (ν 0) (ν 1) ∧ θ 1 = min (ν 0) (ν 1)) →
      ν 0 ≤ 1 ∧ ν 0 ≤ ν 1 ∧ θ 0 = ν 1 + 1 ∧ θ 1 = 1 - ν 0 ∧
      cBottom = (exchangeCasimir (ν 1 : ℝ) (ν 0 : ℝ) : ℂ) ∧ scalar ≠ 0)
    (hhighest : ∃ v : T, v ≠ 0 ∧
      (∀ x y : ℂ, ⁅exchangeH x y,v⁆ = ((θ 0 : ℂ) * x + (θ 1 : ℂ) * y) • v) ∧
      ⁅exchangeE 0,v⁆ = 0 ∧ ⁅exchangeE 1,v⁆ = 0)
    (hJ : ∀ X u, ρ X (j u) = j ⁅(symplecticCoordinateLieEquiv π).symm X,u⁆)
    (hTop : ∀ u, H (Ev (j u)) = d • Ev (j u))
    (hK : ∀ u, K (j u))
    (hΦ : letI : LieRingModule G₂ T := LieRingModule.compLieHom T (exchangeIndependentModuleAction T)
          letI : LieModule ℂ G₂ T := LieModule.compLieHom T (exchangeIndependentModuleAction T)
          letI : LieRingModule G₂ (W₂ ν) := LieRingModule.compLieHom _ (quaternionicSymmetricTensorLieAction ν)
          letI : LieModule ℂ G₂ (W₂ ν) := LieModule.compLieHom _ (quaternionicSymmetricTensorLieAction ν)
          ∃ (Φ : T →ₗ⁅ℂ,G₂⁆ (W₂ ν)) (ψ : (W₂ ν) →ₗ⁅ℂ,G₂⁆ T), Φ ≠ 0 ∧
            (∀ u, Φ u = project (Ev (j u))) ∧ ∀ w, Φ (ψ w) = w) :
    let R := (LieModule.toEnd ℂ exchangeLie T).comp (symplecticCoordinateLieEquiv π).symm.toLieHom
    letI : LieRingModule exchangeLie T := LieRingModule.compLieHom T R
    letI : LieModule ℂ exchangeLie T := LieModule.compLieHom T R
    (∀ w, K (L w)) →
    (∀ X w, ρ X (L w) = L ⁅X,w⁆) →
    (∀ {U : Type} [AddCommGroup U] [Module ℂ U]
        [LieRingModule exchangeLie U] [LieModule ℂ exchangeLie U]
        (J : U →ₗ⁅ℂ,exchangeLie⁆ (p₂ ⊗[ℂ] T)),
      (∀ u : U, exchangeCompactCasimir u = cBottom • u) →
      ∀ u : U, Ev (L (J u)) = scalar • exchangeTraceCoefficient (Ev.comp j) (J u)) →
    False := by
  letI : LieRingModule G₂ T := LieRingModule.compLieHom T (exchangeIndependentModuleAction T)
  letI : LieModule ℂ G₂ T := LieModule.compLieHom T (exchangeIndependentModuleAction T)
  letI : LieRingModule G₂ (W₂ ν) := LieRingModule.compLieHom _ (quaternionicSymmetricTensorLieAction ν)
  letI : LieModule ℂ G₂ (W₂ ν) := LieModule.compLieHom _ (quaternionicSymmetricTensorLieAction ν)
  obtain ⟨v,hv,hH,hA,hB⟩ := hhighest
  obtain ⟨Φ,ψ,hΦ₀,hjΦ,hψ⟩ := hΦ
  by_cases hθ : θ 0 = max (ν 0) (ν 1) ∧ θ 1 = min (ν 0) (ν 1)
  · have hz := hvan v hv (fun x y ↦ by rw [← hθ.1,← hθ.2]; exact hH x y) hA hB
      Φ hΦ₀ j hjΦ hJ hTop hK
    intro _ _ _ _
    apply hΦ₀
    apply LieModuleHom.ext
    intro u
    exact (hjΦ u).trans ((congrArg project (hz u)).trans (map_zero project))
  obtain ⟨hk,hkl,hθ₀,hθ₁,hBottom,hScalar⟩ := hshape hθ
  have returned := exchangeReturnCoefficient ν hk hkl π (Ev.comp j) scalar hScalar cBottom hBottom v hv
    (fun x y ↦ by rw [← hθ₀,← hθ₁]; exact hH x y) hA hB Φ ψ hψ project hjΦ
  refine Exists.elim returned fun U hU ↦ ?_
  refine Exists.elim hU fun hAdd hU₁ ↦ ?_
  refine Exists.elim hU₁ fun hMod hU₂ ↦ ?_
  refine Exists.elim hU₂ fun hFin hU₃ ↦ ?_
  refine Exists.elim hU₃ fun hRing hU₄ ↦ ?_
  refine Exists.elim hU₄ fun hLie hU₅ ↦ ?_
  refine Exists.elim hU₅ fun hIrr hU₆ ↦ ?_
  refine Exists.elim hU₆ fun u huData ↦ ?_
  have hu := huData.1
  have huH := huData.2.1
  have huA := huData.2.2.1
  have huB := huData.2.2.2.1
  have hFibre := huData.2.2.2.2
  letI := hAdd
  letI := hMod
  letI := hFin
  letI := hRing
  letI := hLie
  letI := hIrr
  letI : Nontrivial U := nontrivial_of_ne u 0 hu
  letI : LieRingModule G₂ U := LieRingModule.compLieHom U (exchangeIndependentModuleAction U)
  letI : LieModule ℂ G₂ U := LieModule.compLieHom U (exchangeIndependentModuleAction U)
  refine Exists.elim hFibre fun Ψ' hΨData ↦ ?_
  have hΨ' := hΨData.1
  refine Exists.elim hΨData.2 fun J hJData ↦ ?_
  have hCasimirU := hJData.1
  have hTraceU := hJData.2.1
  have hTrace := hJData.2.2
  let D := LieModule.toEnd ℂ exchangeLie U
  let D' := D.comp (symplecticCoordinateLieEquiv π).symm.toLieHom
  have hzero := hvan u hu (fun x y ↦ by
    rw [max_eq_right hkl,min_eq_left hkl]
    exact huH x y) huA huB Ψ' hΨ'
  intro R
  letI : LieRingModule exchangeLie T := LieRingModule.compLieHom T R
  letI : LieModule ℂ exchangeLie T := LieModule.compLieHom T R
  letI : LieRingModule exchangeLie U := LieRingModule.compLieHom U D'
  letI : LieModule ℂ exchangeLie U := LieModule.compLieHom U D'
  intro hKernel hCompact hreverse
  have he := hreverse J hCasimirU
  have hproj (y : U) : Ψ' y = project (Ev (L (J y))) :=
    (hTrace y).symm.trans (((map_smul project scalar _).symm).trans
      (congrArg project (he y).symm))
  have hz := hzero (L.comp J.toLinearMap) hproj
    (fun X y ↦ (hCompact X (J y)).trans (congrArg L (J.map_lie X y).symm))
    (fun y ↦ exchangeTraceCoefficient_eigen (Ev.comp j) H d hTop (J y) (he y))
    (fun y ↦ hKernel (J y)) u
  exact smul_ne_zero hScalar hTraceU ((he u).symm.trans hz)

end ClassicalFPP.SectionFive.Chamber
