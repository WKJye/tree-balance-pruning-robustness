import ExtensionTreeKernel

/-! Exact transport under a relabelling of the finite support, with an
explicit treatment of insertion or removal of a unary root. -/
namespace TreeInference.Addressed.Compression
open Finset
noncomputable section

def mapPair (f : Address→Address) (b : BranchPair Address) : BranchPair Address :=
  b.map (fun (a,c) => (a.image f,c.image f))

theorem score_transport (s : Finset Address) (f : Address→Address) (hf : Function.Injective f)
    (p q l l' : Address→ℝ) (hl : ∀ e,e≠[]→0<l e) (hl' : ∀ e,e≠[]→0<l' e)
    (hm : ∀ i∈s,q (f i)=p i)
    (hd : ∀ i∈s,∀j∈s, treePathLength l' (f i) (f j)=treePathLength l i j)
    (hb : ∀ i∈s,∀j∈s, branches (s.image f) (f i) (f j)=mapPair f (branches s i j)) :
    score (s.image f) l' hl' q = score s l hl p := by
  have sm (u : Finset Address) (hu : u⊆s) : branchMass (u.image f) q = branchMass u p := by
    unfold branchMass
    exact (sum_image hf.injOn).trans (sum_congr rfl (fun i hi => hm i (hu hi)))
  have bal (i) (hi : i∈s) (j) (hj : j∈s) :
      branchPairBalance q (branches (s.image f) (f i) (f j))=branchPairBalance p (branches s i j) := by
    rw [hb i hi j hj]
    have valid := branches_valid s i j
    cases hs : branches s i j with
    | none => rfl
    | some pair =>
      obtain ⟨a,b⟩ := pair
      rw [hs] at valid
      simp [mapPair,branchPairBalance,sm a valid.1,sm b valid.2.1]
  have ke (i) (hi : i∈s) (j) (hj : j∈s) (k) (hk : k∈s) :
      kernelAt (metric l' hl') (f i) (f j) (f k)=kernelAt (metric l hl) i j k := by
    change 2*treePathLength _ _ _ / (treePathLength _ _ _+treePathLength _ _ _+treePathLength _ _ _) = _
    rw [hd i hi j hj,hd j hj k hk,hd k hk i hi]
    rfl
  have tri (A B : Address→Address→Address→ℝ) (h : ∀i∈s,∀j∈s,∀k∈s,A (f i) (f j) (f k)=B i j k) :
      tripleMean (s.image f) q A = tripleMean s p B := by
    simp only [tripleMean_as_sums,sum_image hf.injOn]
    apply sum_congr rfl
    intro i hi
    apply sum_congr rfl
    intro j hj
    apply sum_congr rfl
    intro k hk
    rw [hm i hi,hm j hj,hm k hk,h i hi j hj k hk]
  unfold score stableScore
  congr 1
  · apply tri
    intro i hi j hj k hk
    rw [ke i hi j hj k hk,bal i hi j hj]
  · exact tri _ _ ke

def stemLength (stem : ℝ) (l : Address→ℝ) : Address→ℝ
  | [] | [_] => stem
  | _::i::p => l (i::p)

theorem stem_positive (stem : ℝ) (hst : 0<stem) (l : Address→ℝ) (hl : ∀e,e≠[]→0<l e)
    (e : Address) (_ : e≠[]) : 0<stemLength stem l e := by
  cases e with
  | nil => exact hst
  | cons a t =>
    cases t with
    | nil => exact hst
    | cons i p => exact hl _ (by simp)

private theorem addPath (a : ℕ) (x : Address) :
    pathEdges (a::x)=insert [] ((pathEdges x).image (List.cons a)) := by
  ext i
  simp [pathEdges,List.inits_cons]

theorem stem_distance (a : ℕ) (stem : ℝ) (l : Address→ℝ) (x y : Address) :
    treePathLength (stemLength stem l) (a::x) (a::y)=treePathLength l x y := by
  unfold treePathLength
  rw [addPath,addPath]
  have sets (u v : Finset Address) :
      insert [] (u.image (List.cons a)) ∪ insert [] (v.image (List.cons a)) =
        insert [] ((u ∪ v).image (List.cons a)) := by
    ext z;simp only [mem_union,mem_insert,image_union];tauto
  rw [sets,sum_insert (by simp),sum_image List.cons_injective.injOn]
  simp only [coordinate,List.nil_prefix,↓reduceIte,sub_self,abs_zero,zero_add]
  apply sum_congr rfl
  intro e he
  cases e with
  | nil => simp [List.cons_prefix_cons]
  | cons b e => simp [List.cons_prefix_cons,stemLength]

private theorem stem_descendants (s : Finset Address) (a : ℕ) (i : Address) :
    descendants (s.image (List.cons a)) (a::i) = (descendants s i).image (List.cons a) := by
  ext z
  cases z with
  | nil => simp [descendants]
  | cons b z => simp [descendants,List.cons_prefix_cons];tauto

theorem stem_branches (s : Finset Address) (a : ℕ) (x y : Address) (hx : x∈s) (hy : y∈s) :
    branches (s.image (List.cons a)) (a::x) (a::y) = mapPair (List.cons a) (branches s x y) := by
  simp only [branches,mem_image_of_mem _ hx,mem_image_of_mem _ hy,hx,hy,and_self,↓reduceIte,
    splitPaths,mapPair]
  cases splitPaths x y with
  | none => rfl
  | some v =>
    obtain ⟨i,j⟩ := v
    simp [stem_descendants]

/-- Prepending a common zero-self-mass unary root of any positive length
leaves the true reference-averaged balance unchanged, irrespective of the
total mass or the number of support points. Read backwards this is root
promotion; the old root can itself carry terminal mass. -/
theorem promote_root (s : Finset Address) (a : ℕ) (p q l : Address→ℝ) (hl : ∀ e,e≠[]→0<l e)
    (stem : ℝ) (hst : 0<stem) (hm : ∀ i∈s,q (a::i)=p i) :
    score (s.image (List.cons a)) (stemLength stem l) (stem_positive stem hst l hl) q = score s l hl p :=
  score_transport s (List.cons a) List.cons_injective p q _ _ _ _ hm
    (fun i _ j _ => stem_distance a stem l i j) (fun i hi j hj => stem_branches s a i j hi hj)

end
end TreeInference.Addressed.Compression
