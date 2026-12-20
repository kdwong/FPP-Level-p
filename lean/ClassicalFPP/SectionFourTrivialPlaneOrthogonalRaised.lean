import ClassicalFPP.SectionFourTrivialPlaneOrthogonalTypes


noncomputable section

set_option quotPrecheck false

open Matrix LieAlgebra LieModule Representation WithConv
open Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour.RealPlane

attribute [local instance 100] LieRing.ofAssociativeRing

private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin 3) ℝ) := isKilling_sp

local notation "G" => Matrix.GeneralLinearGroup (Fin 3) ℂ
local notation "A" => compactSymplecticCoordinateAlgebra 3
local notation "p" => lemma47NativePointOfMatrixHom 3

local notation "O" => planeOrthogonalMatrixGroup

local notation "S" k => Sym[ℂ]^k (Fin 3 → ℂ)
local notation "C" k => symmetricPowerComodule (centralNativeCompactDefining 3)
  (compactCoordinateAlgebraicPointsSeparate 3) k
local notation "D" k => (originalCompactMatrixAction 3 (C k)).comp compactLie.incl

set_option maxHeartbeats 600000 in
/-- The generated raised constituent is the irreducible of highest weight
`2 * (k + 1)`. -/
private theorem nonempty_planeRaisedLieEquiv
    {U W : Type*} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    [LieRingModule compactLie U] [LieModule ℂ compactLie U]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    [LieRingModule compactLie W] [LieModule ℂ compactLie W]
    [LieModule.IsIrreducible ℂ compactLie W]
    (k : ℕ) (hk : k ≠ 0) (u : U)
    (Pu : compact_sl2.HasPrimitiveVectorWith u (2 * (k : ℂ)))
    (v : W) (Pv : compact_sl2.HasPrimitiveVectorWith v (2 * (((k + 1 : ℕ) : ℂ)))) :
    Nonempty (targetSubmodule (k : ℂ) u ≃ₗ⁅ℂ,compactLie⁆ W) := by
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one ℂ Pu.ne_zero
  have hφ₀ : φ u ≠ 0 := by rw [hφ]; exact one_ne_zero
  let T := targetSubmodule (k : ℂ) u
  let _ : Module.Finite ℂ (symmetricTracefree ⊗[ℂ] U) :=
    Module.Finite.of_basis ((Module.finBasis ℂ symmetricTracefree).tensorProduct (Module.finBasis ℂ U))
  let _ : Module.Finite ℂ T :=
    FiniteDimensional.of_injective (K := ℂ) (V := T) (V₂ := symmetricTracefree ⊗[ℂ] U)
      T.incl.toLinearMap (fun _ _ h ↦ Subtype.ext h)
  let _ : IsNoetherian ℂ T := isNoetherian_of_isNoetherianRing_of_finite ℂ T
  let _ : LieModule.IsIrreducible ℂ compactLie T := targetSubmodule_irreducible φ k hk u Pu hφ₀
  let z : T := ⟨targetHighest (k : ℂ) u, LieSubmodule.subset_lieSpan (Set.mem_singleton _)⟩
  have hp := targetHighest_primitive φ (Nat.cast_ne_zero.mpr hk) u Pu hφ₀
  have hz : compact_sl2.HasPrimitiveVectorWith z (2 * ((k : ℂ) + 1)) :=
    ⟨fun h ↦ hp.ne_zero (congrArg Subtype.val h), Subtype.ext hp.lie_h, Subtype.ext hp.lie_e⟩
  exact TauCeti.nonempty_lieModuleEquiv_of_hasPrimitiveVectorWith
    (M := T) (M' := W) (n := 2 * (k + 1)) compact_sl2_spans (by simpa using hz) (by simpa using Pv)

set_option maxHeartbeats 2300000 in
set_option cleanup.letToHave false in
set_option maxRecDepth 2800 in
/-- The raised tensor constituent has the same algebraic orthogonal
central sign as the lower one. The compact Lie equivalence with any
degree-`k+1` model with that sign is an orthogonal point equivalence. -/
theorem exists_planeOrthogonalRaisedComparison
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (c : RationalRepresentation A V)
    (k : ℕ) (hk : k ≠ 0) (eigenvalue : ℂ) (hSignSquare : eigenvalue ^ 2 = 1)
    (hSign : ∀ v, atPoint (p (-(1 : G))).ofConv c v = eigenvalue • v) :
    letI : LieRingModule compactLie V := LieRingModule.compLieHom V
      ((originalCompactMatrixAction 3 c).comp compactLie.incl)
    letI : LieModule ℂ compactLie V := LieModule.compLieHom V
      ((originalCompactMatrixAction 3 c).comp compactLie.incl)
    ∀ (P : LieSubmodule ℂ compactLie V)
      (hP : ∀ g : O, ∀ v ∈ P, atPoint (p g.val).ofConv c v ∈ P)
      [LieModule.IsIrreducible ℂ compactLie P] (v : P)
      (_ : compact_sl2.HasPrimitiveVectorWith v (2 * (((k+1 : ℕ) : ℂ)))),
    letI : LieRingModule compactLie (S k) := LieRingModule.compLieHom _ (D k)
    letI : LieModule ℂ compactLie (S k) := LieModule.compLieHom _ (D k)
    ∃ (U : LieSubmodule ℂ compactLie (S k)) (u : U)
      (d : RationalRepresentation A (S k))
      (hU : ∀ g : O, ∀ v ∈ U, atPoint (p g.val).ofConv d v ∈ U),
      LieModule.IsIrreducible ℂ compactLie U ∧
      compact_sl2.HasPrimitiveVectorWith u (2 * (k : ℂ)) ∧
      (∀ X : compactLie, originalCompactMatrixAction 3 d X.val =
        originalCompactMatrixAction 3 (C k) X.val) ∧
      (∀ v, atPoint (p (-(1 : G))).ofConv d v = eigenvalue • v) ∧
      let τ := planeNativeOrthogonalType d U.toSubmodule hU
      let T := targetSubmodule (k : ℂ) u
      ∃ (σ : Representation ℂ O T),
        (∀ g z, (σ g z).val = (planeOrthogonalSymmetric.tprod τ) g z.val) ∧
        ∃ F : σ.Equiv (planeNativeOrthogonalType c P.toSubmodule hP),
          ∀ (X : compactLie) (z : T), (F ⁅X,z⁆).val =
            originalCompactMatrixAction 3 c X.val (F z).val := by
  classical
  let lie := (originalCompactMatrixAction 3 c).comp compactLie.incl
  letI : LieRingModule compactLie V := LieRingModule.compLieHom V lie
  letI : LieModule ℂ compactLie V := LieModule.compLieHom V lie
  intro P hP _ v Pv
  letI : LieRingModule compactLie (S k) := LieRingModule.compLieHom _ (D k)
  letI : LieModule ℂ compactLie (S k) := LieModule.compLieHom _ (D k)
  have htype := exists_planeNative_symmetricType_with_scalar k eigenvalue hSignSquare
  rcases htype with ⟨U, d, hI, ⟨u, Pu⟩, hD, hSign', hs⟩
  let hU (g : O) := hs g.val g.property
  let τ := planeNativeOrthogonalType d U.toSubmodule hU
  have hLie (X : compactLie) (z : U) :
      (⁅X,z⁆ : U).val = originalCompactMatrixAction 3 d X.val z := by rw [hD]; rfl
  let i : symmetricTracefree →ₗ[ℂ] symmetricMatrices (Fin 3) :=
    { toFun := fun X ↦ ⟨X.val, X.property.1⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let J : (symmetricTracefree ⊗[ℂ] U) →ₗ[ℂ] (symmetricMatrices (Fin 3) ⊗[ℂ] (S k)) :=
    TensorProduct.map i U.toSubmodule.subtype
  have hi : Function.Injective i := fun _ _ h ↦
    Subtype.ext (congrArg (fun X : symmetricMatrices (Fin 3) ↦ X.val) h)
  letI : Module.Flat ℂ U := Module.Flat.of_free
  letI : FiniteDimensional ℂ (S k) :=
    Module.Finite.of_surjective (SymmetricPower.mk ℂ (Fin k) (Fin 3 → ℂ))
      (LinearMap.range_eq_top.mp (SymmetricPower.range_mk ℂ (Fin k) (Fin 3 → ℂ)))
  letI : FiniteDimensional ℂ U := inferInstanceAs (FiniteDimensional ℂ U.toSubmodule)
  have hJ := TensorProduct.map_injective_of_flat_flat i U.toSubmodule.subtype hi U.toSubmodule.subtype_injective
  letI := lemma47SymmetricSquare 3
  letI := d
  let M : RationalRepresentation A (symmetricMatrices (Fin 3) ⊗[ℂ] (S k)) :=
    TauCeti.Comodule.tensor ℂ (ℂ ⊗[ℝ] A) (symmetricMatrices (Fin 3)) (S k)
  let V₁ := targetSubmodule (k : ℂ) u
  let W : Submodule ℂ (symmetricMatrices (Fin 3) ⊗[ℂ] (S k)) := V₁.toSubmodule.map J
  let f₁ : V₁ →ₗ[ℂ] W :=
    (J.comp V₁.incl.toLinearMap).codRestrict _ fun x ↦ ⟨x.val, x.property, rfl⟩
  have hf₁ : Function.Bijective f₁ := by
    refine ⟨fun x y h ↦ Subtype.ext (hJ (congrArg Subtype.val h)), ?_⟩
    rintro ⟨_, z, hz, rfl⟩
    exact ⟨⟨z, hz⟩, rfl⟩
  let E : V₁ ≃ₗ[ℂ] W := LinearEquiv.ofBijective f₁ hf₁
  have hstab (g : O) : ∀ v ∈ W, atPoint (p g.val).ofConv M v ∈ W := by
    rintro _ ⟨z,hz,rfl⟩
    exact planeNativeTarget_stable (V := S k) (W := U)
      d U.toSubmodule.subtype U.toSubmodule.subtype_injective
      hLie eigenvalue (fun z ↦ hSign' z) k u g.val g.property ⟨z,hz⟩
  let σ₀ : Representation ℂ O W := planeNativeOrthogonalType
    (V := symmetricMatrices (Fin 3) ⊗[ℂ] (S k)) M W hstab
  let σ : Representation ℂ O V₁ := ((E.symm.conjAlgEquiv ℂ).toAlgHom.toMonoidHom).comp σ₀
  have hσ (g : O) (z : V₁) : (σ g z).val = (planeOrthogonalSymmetric.tprod τ) g z.val := by
    apply hJ
    have hm (z : symmetricTracefree ⊗[ℂ] U) :
        J ((planeOrthogonalSymmetric.tprod τ) g z) = atPoint (p g.val).ofConv M (J z) := by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add,hx,hy]
      | tmul X u =>
        have hg : (originalNativeSymplecticMatrixCoordinates 3).points (p g.val) = g.val :=
          lemma47NativePointOfMatrix_apply 3 g.val
        rw [Representation.tprod_apply, TensorProduct.map_tmul, TensorProduct.map_tmul,
          TensorProduct.map_tmul, atPoint_tensor, lemma47SymmetricSquare_atPoint, hg]
        rfl
    have h₁ : E (σ g z) = σ₀ g (E z) := E.apply_symm_apply (σ₀ g (E z))
    have h₂ : J (σ g z).val = atPoint (p g.val).ofConv M (J z.val) :=
      congrArg Subtype.val h₁
    exact h₂.trans (hm z.val).symm
  let _ : FiniteDimensional ℂ P := inferInstanceAs (FiniteDimensional ℂ P.toSubmodule)
  let F : V₁ ≃ₗ⁅ℂ,compactLie⁆ P :=
    Classical.choice (nonempty_planeRaisedLieEquiv k hk u Pu v Pv)
  have hJL (X : compactLie) (z : symmetricTracefree ⊗[ℂ] U) :
      J (TensorProduct.LieModule.hasBracketAux X z) = originalCompactMatrixAction 3 M X.val (J z) := by
    let T := originalCompactTangentEquiv 3 ((originalNativeCompactLieEquiv 3).symm X.val)
    let L₁ : Module.End ℂ (symmetricTracefree ⊗[ℂ] U) := TensorProduct.LieModule.hasBracketAux X
    let L₂ : Module.End ℂ (symmetricMatrices (Fin 3) ⊗[ℂ] (S k)) :=
      (LinearMap.tensorComponent (tangentFunctional _ T)).comp M.coact
    have h : J.comp L₁ = L₂.comp J := by
      apply TensorProduct.ext'
      intro Y w
      change J (⁅X, Y ⊗ₜ[ℂ] w⁆) = originalCompactMatrixAction 3 M X.val (J (Y ⊗ₜ[ℂ] w))
      rw [TensorProduct.LieModule.lie_tmul_right,map_add,TensorProduct.map_tmul,TensorProduct.map_tmul]
      have hd := differential_tensor T (i Y) (w : S k)
      change originalCompactMatrixAction 3 M X.val (i Y ⊗ₜ[ℂ] (w : S k)) =
        originalCompactMatrixAction 3 (lemma47SymmetricSquare 3) X.val (i Y) ⊗ₜ[ℂ] (w : S k) +
          i Y ⊗ₜ[ℂ] originalCompactMatrixAction 3 d X.val w at hd
      rw [show J (Y ⊗ₜ[ℂ] w) = i Y ⊗ₜ[ℂ] (w : S k) from rfl, hd, ← hLie]
      congr 2
      apply Subtype.ext
      change (i ⁅X,Y⁆).val = (originalCompactMatrixAction 3 (lemma47SymmetricSquare 3) X.val (i Y)).val
      rw [lemma47SymmetricSquare_matrixAction]
      change X.val * Y.val - Y.val * X.val = X.val * Y.val + Y.val * X.val.transpose
      rw [(LieAlgebra.Orthogonal.mem_so (Fin 3) ℂ X.val).mp X.property,Matrix.mul_neg,sub_eq_add_neg]
    exact LinearMap.congr_fun h z
  have hJM (z : V₁) :
      atPoint (p (-(1 : G))).ofConv M (J z.val) = eigenvalue • J z.val := by
    let N : O := ⟨-1, by
      change (-(1 : Matrix (Fin 3) (Fin 3) ℂ)).transpose * (-(1 : Matrix (Fin 3) (Fin 3) ℂ)) = 1
      simp⟩
    have hN (x : symmetricTracefree ⊗[ℂ] U) :
        (planeOrthogonalSymmetric.tprod τ) N x = eigenvalue • x := by
      induction x using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add,hx,hy,smul_add]
      | tmul X w =>
        rw [Representation.tprod_apply,TensorProduct.map_tmul]
        change (planeOrthogonalSymmetric N X) ⊗ₜ[ℂ] τ N w = eigenvalue • (X ⊗ₜ[ℂ] w)
        have hX : planeOrthogonalSymmetric N X = X := Subtype.ext (by simp [N,planeOrthogonalSymmetric,
          planeOrthogonalCongruence])
        have hw : τ N w = eigenvalue • w := Subtype.ext (hSign' w)
        rw [hX,hw,TensorProduct.tmul_smul]
    have h := congrArg J ((hσ N z).trans (hN z.val))
    rw [map_smul] at h
    exact (congrArg Subtype.val (E.apply_symm_apply (σ₀ N (E z)))).symm.trans h
  let L : W →ₗ[ℂ] P := F.toLinearEquiv.toLinearMap.comp E.symm.toLinearMap
  have hL_apply (z : V₁) : L (E z) = F z := by
    change F (E.symm (E z)) = F z
    exact congrArg F (E.symm_apply_apply z)
  have hLM (X : compactLie) (x : W) : originalCompactMatrixAction 3 M X.val x ∈ W := by
    obtain ⟨z, hz⟩ := E.surjective x
    have hx : (x : symmetricMatrices (Fin 3) ⊗[ℂ] (S k)) = J z.val :=
      (congrArg Subtype.val hz).symm
    rw [hx]
    exact ⟨(⁅X,z⁆ : V₁).val, (⁅X,z⁆ : V₁).property, hJL X z.val⟩
  have hLL (X : compactLie) (x : W) :
      (L ⟨originalCompactMatrixAction 3 M X.val x,hLM X x⟩ : V) =
        originalCompactMatrixAction 3 c X.val (L x) := by
    obtain ⟨z,rfl⟩ := E.surjective x
    have hz : (⟨originalCompactMatrixAction 3 M X.val (E z),hLM X (E z)⟩ : W) =
        E ⁅X,z⁆ := Subtype.ext (hJL X z.val).symm
    have hleft : L ⟨originalCompactMatrixAction 3 M X.val (E z),hLM X (E z)⟩ = F ⁅X,z⁆ :=
      (congrArg L hz).trans (hL_apply ⁅X,z⁆)
    have hright : (F z).val = (L (E z)).val := congrArg Subtype.val (hL_apply z).symm
    calc
      _ = (F ⁅X,z⁆).val := congrArg Subtype.val hleft
      _ = (⁅X, F z⁆ : P).val := congrArg Subtype.val (F.map_lie X z)
      _ = _ := congrArg (originalCompactMatrixAction 3 c X.val) hright
  have hWL (x : W) : atPoint (p (-(1 : G))).ofConv M x.val = eigenvalue • x.val := by
    obtain ⟨z,rfl⟩ := E.surjective x
    exact hJM z
  have hLpoint (g : O) (x : W) :
      L (σ₀ g x) = planeNativeOrthogonalType c P.toSubmodule hP g (L x) := by
    obtain ⟨v',hv',hF'⟩ := planeNativeEquiv_atOrthogonalPoint M c W P.toSubmodule L
      (fun X v hv ↦ hLM X ⟨v,hv⟩) (fun X v hv ↦ P.lie_mem (x := X) hv)
      hLL eigenvalue hWL (fun v ↦ hSign v) g.val g.property x
    have hv : v' = σ₀ g x := Subtype.ext hv'
    rw [hv] at hF'
    exact Subtype.ext hF'
  refine ⟨U, u, d, hU, hI, Pu, hD, hSign', σ, hσ, Representation.Equiv.mk F.toLinearEquiv ?_,
    fun X z ↦ congrArg Subtype.val (F.map_lie X z)⟩
  intro g
  apply LinearMap.ext
  intro z
  change L (σ₀ g (E z)) = planeNativeOrthogonalType c P.toSubmodule hP g (F z)
  exact (hLpoint g (E z)).trans (congrArg (planeNativeOrthogonalType c P.toSubmodule hP g) (hL_apply z))

end ClassicalFPP.SectionFour.RealPlane
