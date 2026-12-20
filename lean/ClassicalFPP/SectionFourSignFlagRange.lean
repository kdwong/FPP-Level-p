import ClassicalFPP.SectionFourSignExteriorFlags

/-! Exterior flags in the original compact type of the prescribed highest weight. -/

noncomputable section

open Matrix Module TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

variable {n a b : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
local notation "C" => ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra n
local notation "E" => (⋀[ℂ]^a (Fin n → ℂ)) ⊗[ℂ] (⋀[ℂ]^b (Fin n → ℂ))

private theorem exteriorPower_ordered_basis_change (B : Basis (Fin n) ℂ (Fin n → ℂ))
    {k : ℕ} (hk : k ≤ n) :
    exteriorPower.map k ((Pi.basisFun ℂ (Fin n)).equiv B (Equiv.refl _)).toLinearMap
      (centralExteriorHighestVector hk) = B.exteriorPower k (centralExteriorSubset hk) := by
  rw [centralExteriorHighestVector, exteriorPower.basis_apply, exteriorPower.basis_apply,
    exteriorPower.map_apply_ιMulti_family]
  congr 1
  funext i
  exact (Pi.basisFun ℂ (Fin n)).equiv_apply i B (Equiv.refl _)

private theorem mem_range_of_atPoint_smul
    (c : TauCeti.Comodule ℂ C V) (d : TauCeti.Comodule ℂ C E)
    (p : C →ₐ[ℂ] ℂ) (f : V →ₗ[ℂ] E)
    (hcol : f.rTensor C ∘ₗ c.coact = d.coact ∘ₗ f)
    (u t : E) (hu : u ∈ f.range) (z : ℂ) (hz : z ≠ 0)
    (ht : atPoint p d u = z • t) : t ∈ f.range := by
  obtain ⟨v, hv⟩ := hu
  have hv' : f v = u := hv
  have hNat : atPoint (V := E) p d (f v) = f (atPoint (V := V) p c v) := by
    have he : f.rTensor C (c.coact v) = d.coact (f v) := LinearMap.congr_fun hcol v
    change LinearMap.tensorComponent p.toLinearMap (d.coact (f v)) =
      f (LinearMap.tensorComponent p.toLinearMap (c.coact v))
    rw [← he, LinearMap.rTensor_def, LinearMap.tensorComponent_map, LinearMap.comp_id]
  have hu' : atPoint (V := E) p d (f v) = atPoint (V := E) p d u :=
    congrArg (atPoint (V := E) p d) hv'
  have hfv : f (atPoint p c v) = z • t :=
    hNat.symm.trans (hu'.trans ht)
  have hs : z⁻¹ • (z • t) = t := inv_smul_smul₀ hz t
  have hg : f (z⁻¹ • atPoint p c v) = z⁻¹ • f (atPoint p c v) :=
    f.map_smul z⁻¹ (atPoint p c v)
  exact ⟨z⁻¹ • atPoint p c v, hg.trans ((congrArg (fun y : E ↦ z⁻¹ • y) hfv).trans hs)⟩

/-- The two defining actions of a compact point preserve the image of a
compact intertwiner in the exterior tensor with inverse determinant twist. -/
theorem exteriorTensorDetInverse_point_tmul_mem_range
    (c : TauCeti.Comodule ℂ C V) (p : C →ₐ[ℂ] ℂ)
    (u : ⋀[ℂ]^a (Fin n → ℂ)) (w : ⋀[ℂ]^b (Fin n → ℂ)) (f : V →ₗ[ℂ] E)
    (hcol : f.rTensor C ∘ₗ c.coact = (centralNativeExteriorTensorDetInverse n a b).coact ∘ₗ f)
    (hf : u ⊗ₜ[ℂ] w ∈ f.range) :
    exteriorPower.map a (atPoint p (centralNativeCompactDefining n)) u ⊗ₜ[ℂ]
      exteriorPower.map b (atPoint p (centralNativeCompactDefining n)) w ∈ f.range := by
  let χ : GroupLike ℂ C := (centralNativeDeterminant n)⁻¹
  let q : ℂˣ := Units.map p.toMonoidHom ((GroupLike.toUnits ℂ) χ)
  have hz : p (χ : C) ≠ 0 := q.ne_zero
  let d : TauCeti.Comodule ℂ C E := centralNativeExteriorTensorDetInverse n a b
  let t : E := exteriorPower.map a (atPoint p (centralNativeCompactDefining n)) u ⊗ₜ[ℂ]
    exteriorPower.map b (atPoint p (centralNativeCompactDefining n)) w
  have ht : atPoint p d (u ⊗ₜ[ℂ] w) = p (χ : C) • t :=
    exteriorTensorDetInverse_atPoint (n := n) (a := a) (b := b) p u w
  change t ∈ f.range
  exact mem_range_of_atPoint_smul (n := n) (a := a) (b := b) c d p f
    hcol (u ⊗ₜ[ℂ] w) t hf (p (χ : C)) hz ht

/-- The exterior tensor of the two initial segments of any ordered basis
lies in the compact subrepresentation containing the highest exterior tensor. -/
theorem exteriorTensorDetInverse_flag_mem_range
    (c : TauCeti.Comodule ℂ C V) (ha : a ≤ n) (hb : b ≤ n)
    (B : Basis (Fin n) ℂ (Fin n → ℂ)) (f : V →ₗ[ℂ] E)
    (hcol : f.rTensor C ∘ₗ c.coact = (centralNativeExteriorTensorDetInverse n a b).coact ∘ₗ f)
    (hf : centralExteriorHighestVector ha ⊗ₜ[ℂ] centralExteriorHighestVector hb ∈ f.range) :
    B.exteriorPower a (centralExteriorSubset ha) ⊗ₜ[ℂ]
      B.exteriorPower b (centralExteriorSubset hb) ∈ f.range := by
  let B₀ := Pi.basisFun ℂ (Fin n)
  let e := B₀.equiv B (Equiv.refl _)
  let U := Matrix.GeneralLinearGroup.toLin.symm (LinearMap.GeneralLinearGroup.ofLinearEquiv e)
  have hU : U.val.toLin' = e.toLinearMap := by
    have h := (Matrix.GeneralLinearGroup.toLin (n := Fin n) (R := ℂ)).apply_symm_apply
      (LinearMap.GeneralLinearGroup.ofLinearEquiv e)
    exact congrArg Units.val h
  have h := exteriorTensorDetInverse_point_tmul_mem_range c (nativePointOfMatrix U)
    (centralExteriorHighestVector ha)
    (centralExteriorHighestVector hb) f hcol hf
  rwa [nativeDefining_atPointOfMatrix, hU, exteriorPower_ordered_basis_change B ha,
    exteriorPower_ordered_basis_change B hb] at h

/-- The exterior basis vector of an initial segment is the wedge in the natural order. -/
theorem exteriorPower_initial_basis (B : Basis (Fin n) ℂ (Fin n → ℂ))
    {k : ℕ} (hk : k ≤ n) :
    B.exteriorPower k (centralExteriorSubset hk) =
      exteriorPower.ιMulti ℂ k (fun i ↦ B (Fin.castLE hk i)) := by
  let S := centralExteriorSubset hk
  have h : (Set.powersetCard.ofFinEmbEquiv.symm S : Fin k → Fin n) = Fin.castLE hk := by
    symm
    apply Finset.orderEmbOfFin_unique S.prop
    · intro i
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩
    · exact Fin.strictMono_castLE hk
  rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family]
  exact congrArg (exteriorPower.ιMulti ℂ k) (funext fun i ↦ congrArg B (congrFun h i))

/-- An ordered coordinate frame and its initial subframe yield an
exterior tensor in the image of the compact intertwiner. -/
theorem exteriorTensorDetInverse_orderedFlag_mem_range
    (c : TauCeti.Comodule ℂ C V) (ha : a ≤ n) (hba : b ≤ a)
    (B : Basis (Fin n) ℂ (Fin n → ℂ)) (i : Fin a ↪ Fin n) (f : V →ₗ[ℂ] E)
    (hcol : f.rTensor C ∘ₗ c.coact = (centralNativeExteriorTensorDetInverse n a b).coact ∘ₗ f)
    (hf : centralExteriorHighestVector ha ⊗ₜ[ℂ] centralExteriorHighestVector (hba.trans ha) ∈ f.range) :
    exteriorPower.ιMulti ℂ a (fun j ↦ B (i j)) ⊗ₜ[ℂ]
      exteriorPower.ιMulti ℂ b (fun j ↦ B (i (Fin.castLE hba j))) ∈ f.range := by
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair (Fin.castLE ha) i
    (Fin.strictMono_castLE ha).injective i.injective
  let B' := B.reindex σ.symm
  have hB' (k : ℕ) (hk : k ≤ a) :
      B'.exteriorPower k (centralExteriorSubset (hk.trans ha)) =
        exteriorPower.ιMulti ℂ k (fun j ↦ B (i (Fin.castLE hk j))) := by
    rw [exteriorPower_initial_basis]
    apply congrArg (exteriorPower.ιMulti ℂ k)
    funext j
    change (B.reindex σ.symm) (Fin.castLE (hk.trans ha) j) = _
    rw [Basis.reindex_apply, Equiv.symm_symm]
    exact congrArg B (hσ (Fin.castLE hk j))
  have h := exteriorTensorDetInverse_flag_mem_range c ha (hba.trans ha) B' f hcol hf
  rw [hB' a le_rfl, hB' b hba] at h
  simpa only [Fin.castLE_refl] using h

/-- The tensor of two nested coordinate wedges lies in the image
of the compact intertwiner carrying the highest tensor. -/
theorem exteriorTensorDetInverse_nestedCoordinate_mem_range
    (c : TauCeti.Comodule ℂ C V) (ha : a ≤ n) (hba : b ≤ a)
    (B : Basis (Fin n) ℂ (Fin n → ℂ))
    (S : Set.powersetCard (Fin n) a) (T : Set.powersetCard (Fin n) b) (hTS : T.val ⊆ S.val)
    (f : V →ₗ[ℂ] E)
    (hcol : f.rTensor C ∘ₗ c.coact = (centralNativeExteriorTensorDetInverse n a b).coact ∘ₗ f)
    (hf : centralExteriorHighestVector ha ⊗ₜ[ℂ] centralExteriorHighestVector (hba.trans ha) ∈ f.range) :
    B.exteriorPower a S ⊗ₜ[ℂ] B.exteriorPower b T ∈ f.range := by
  let inc : T.val ↪ S.val :=
    ⟨fun x ↦ ⟨x.val, hTS x.prop⟩,
      fun _ _ h ↦ Subtype.ext (congrArg (fun y : S.val ↦ y.val) h)⟩
  let oS := S.val.orderIsoOfFin S.prop
  let oT := T.val.orderIsoOfFin T.prop
  let e := oT.toEquiv.toEmbedding.trans (inc.trans oS.symm.toEquiv.toEmbedding)
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair (Fin.castLE hba) e
    (Fin.strictMono_castLE hba).injective e.injective
  let i := σ.toEmbedding.trans (S.val.orderEmbOfFin S.prop).toEmbedding
  have hi (j : Fin b) : i (Fin.castLE hba j) = T.val.orderEmbOfFin T.prop j := by
    change S.val.orderEmbOfFin S.prop (σ (Fin.castLE hba j)) = _
    rw [hσ]
    change (oS (oS.symm (inc (oT j)))).val = _
    rw [OrderIso.apply_symm_apply]
    rfl
  have h := exteriorTensorDetInverse_orderedFlag_mem_range c ha hba B i f hcol hf
  have hT : exteriorPower.ιMulti ℂ b (fun j ↦ B (i (Fin.castLE hba j))) = B.exteriorPower b T := by
    simp_rw [hi]
    rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family]
    rfl
  rw [hT] at h
  have hS : B.exteriorPower a S = Equiv.Perm.sign σ • exteriorPower.ιMulti ℂ a (fun j ↦ B (i j)) := by
    rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family]
    exact (exteriorPower.ιMulti ℂ a).map_congr_perm (fun j ↦ B (S.val.orderEmbOfFin S.prop j)) σ
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
  · simpa only [hS, hs, one_smul] using h
  · rw [hS, hs, Units.neg_smul, one_smul, TensorProduct.neg_tmul]
    let _ : AddCommGroup E := TensorProduct.addCommGroup
    exact Submodule.neg_mem f.range h

end ClassicalFPP.SectionFour
