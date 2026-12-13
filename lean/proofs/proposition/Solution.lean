import Target
import Mathlib

open scoped Pointwise

private theorem triple_card_lower {G : Type*} [AddCommGroup G] [LinearOrder G]
    [IsOrderedAddMonoid G] {A : Finset G} (hA : A.Nonempty) :
    3 * A.card - 2 ≤ ((A+A)+A).card := by
  have hd := cauchy_davenport_add_of_linearOrder_isCancelAdd hA hA
  have hDouble : (A+A).Nonempty := hA.add hA
  have ht := cauchy_davenport_add_of_linearOrder_isCancelAdd (s := A+A) (t := A) hDouble hA
  change A.card + A.card - 1 ≤ (A+A).card at hd
  change (A+A).card + A.card - 1 ≤ ((A+A)+A).card at ht
  have hpos := hA.card_pos
  omega

private theorem triple_card_upper {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) : ((A+A)+A).card ≤ (A.card+2).choose 3 := by
  classical
  let S := Sym (↥A) 3
  let f (s : S) : G := ((s : Multiset (↥A)).map (fun a => (a : G))).sum
  have hSub : (A+A)+A ⊆ Finset.univ.image f := by
    intro x hx
    obtain ⟨y,hy,z,hz,rfl⟩ := Finset.mem_add.mp hx
    obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_add.mp hy
    let s : S := Sym.cons ⟨a,ha⟩ (Sym.cons ⟨b,hb⟩ (Sym.cons ⟨z,hz⟩ (Sym.nil : Sym (↥A) 0)))
    apply Finset.mem_image.mpr
    refine ⟨s,Finset.mem_univ _,?_⟩
    change (Multiset.map (fun x : ↥A => (x : G))
      (⟨a,ha⟩ ::ₘ ⟨b,hb⟩ ::ₘ ⟨z,hz⟩ ::ₘ 0)).sum = a+b+z
    simp [add_assoc]
  refine (Finset.card_le_card hSub).trans ((Finset.card_image_le).trans ?_)
  rw [Finset.card_univ, ← Nat.card_eq_fintype_card, Sym.natCard_sym_eq_choose]
  simp

private theorem triple_map_add {G : Type*} [AddCommGroup G] [DecidableEq G]
    (f : ℕ ↪ G) (hf : ∀ a b, f (a+b) = f a+f b) (A B : Finset ℕ) :
    (A+B).map f = A.map f+B.map f := by
  ext x
  constructor
  · intro hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_add.mp hi
    exact Finset.mem_add.mpr ⟨f a, Finset.mem_map.mpr ⟨a,ha,rfl⟩,
      f b, Finset.mem_map.mpr ⟨b,hb,rfl⟩, (hf _ _).symm⟩
  · intro hx
    obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_add.mp hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hb
    exact Finset.mem_map.mpr ⟨i+j,Finset.add_mem_add hi hj,hf _ _⟩

private theorem triple_transfer {G : Type*} [AddCommGroup G] [LinearOrder G]
    [IsOrderedAddMonoid G] [Nontrivial G] (A : Finset ℕ) :
    ∃ B : Finset G, B.card = A.card ∧ ((B+B)+B).card = ((A+A)+A).card := by
  classical
  obtain ⟨d,hd⟩ := exists_gt (0:G)
  let f : ℕ ↪ G := ⟨fun n => n • d, (nsmul_left_strictMono hd).injective⟩
  have hf (a b : ℕ) : f (a+b) = f a + f b := add_nsmul d a b
  refine ⟨A.map f, Finset.card_map _, ?_⟩
  rw [← triple_map_add f hf, ← triple_map_add f hf, Finset.card_map]

private theorem sumset_staircase {G : Type*} [AddCommGroup G] [LinearOrder G]
    [IsOrderedAddMonoid G] [DecidableEq G] {A B : Finset G}
    (hA : A.Nonempty) (hB : B.Nonempty)
    (hCard : (A+B).card = A.card+B.card-1) :
    A+B = (A+{B.min' hB}) ∪ ({A.max' hA}+B) := by
  let a := A.max' hA
  let b := B.min' hB
  have ha : a ∈ A := Finset.max'_mem _ _
  have hb : b ∈ B := Finset.min'_mem _ _
  have hSub : (A+{b}) ∪ ({a}+B) ⊆ A+B := Finset.union_subset
    (Finset.add_subset_add_left (Finset.singleton_subset_iff.mpr hb))
    (Finset.add_subset_add_right (Finset.singleton_subset_iff.mpr ha))
  have hInter : (A+{b}) ∩ ({a}+B) = {a+b} := by
    ext x
    constructor
    · intro hx
      obtain ⟨u,hu,v,hv,rfl⟩ := Finset.mem_add.mp (Finset.mem_inter.mp hx).1
      obtain ⟨s,hs,t,ht,he⟩ := Finset.mem_add.mp (Finset.mem_inter.mp hx).2
      have hv' := Finset.mem_singleton.mp hv
      have hs' := Finset.mem_singleton.mp hs
      subst v
      subst s
      have hU : u ≤ a := Finset.le_max' _ _ hu
      have hT : b ≤ t := Finset.min'_le _ _ ht
      have hEq : u+b = a+b := le_antisymm (add_le_add hU le_rfl)
        (he ▸ add_le_add le_rfl hT)
      exact Finset.mem_singleton.mpr hEq
    · intro hx
      have he := Finset.mem_singleton.mp hx
      subst x
      exact Finset.mem_inter.mpr ⟨Finset.add_mem_add ha (by simp),
        Finset.add_mem_add (by simp) hb⟩
  have hCount := Finset.card_union_add_card_inter (A+{b}) ({a}+B)
  rw [hInter, Finset.card_singleton, Finset.card_add_singleton, Finset.card_singleton_add] at hCount
  exact (Finset.eq_of_subset_of_card_le hSub (by omega)).symm

private theorem sumset_staircase_shift {G : Type*} [AddCommGroup G] [LinearOrder G]
    [IsOrderedAddMonoid G] [DecidableEq G] {A B : Finset G}
    (hA : A.Nonempty) (hB : B.Nonempty)
    (hCard : (A+B).card = A.card+B.card-1)
    {b₁ : G} (hb₁ : b₁ ∈ B) (hPos : B.min' hB < b₁)
    (hNext : ∀ b ∈ B, b < b₁ → b = B.min' hB)
    {a : G} (ha : a ∈ A) (ha' : a < A.max' hA) :
    a+(b₁-B.min' hB) ∈ A := by
  have hSum : a+b₁ ∈ A+B := Finset.add_mem_add ha hb₁
  rw [sumset_staircase hA hB hCard] at hSum
  have hLeft : a+b₁ ∈ A+{B.min' hB} := by
    rcases Finset.mem_union.mp hSum with h | h
    · exact h
    · obtain ⟨m,hm,b,hb,he⟩ := Finset.mem_add.mp h
      rw [Finset.mem_singleton.mp hm] at he
      have hlt : b < b₁ := by
        by_contra! hle
        have h₀ : a+b₁ < A.max' hA+b₁ := add_lt_add_left ha' b₁
        have h₁ : A.max' hA+b₁ ≤ A.max' hA+b := add_le_add le_rfl hle
        exact (ne_of_lt (h₀.trans_le h₁)) he.symm
      rw [hNext b hb hlt] at he
      exact he ▸ Finset.add_mem_add (Finset.max'_mem _ _) (Finset.mem_singleton_self _)
  obtain ⟨u,hu,b,hb,he⟩ := Finset.mem_add.mp hLeft
  rw [Finset.mem_singleton.mp hb] at he
  have hEq : a+(b₁-B.min' hB) = u := by
    apply add_right_cancel (b := B.min' hB)
    simpa [add_assoc, sub_add_cancel] using he.symm
  exact hEq.symm ▸ hu

private theorem sumset_shift_predecessor {G : Type*} [AddCommGroup G] [LinearOrder G]
    [IsOrderedAddMonoid G] [DecidableEq G] {A : Finset G}
    (hA : A.Nonempty) {d : G} (hd : 0 < d)
    (hShift : ∀ x ∈ A, x < A.max' hA → x+d ∈ A)
    {y : G} (hy : y ∈ A) (hy' : y ≠ A.min' hA) :
    ∃ x ∈ A, x+d = y := by
  let lo := A.min' hA
  let hi := A.max' hA
  let f : G ↪ G := ⟨fun x => x+d, fun _ _ h => add_right_cancel h⟩
  have hSub : (A.erase hi).map f ⊆ A.erase lo := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hy
    obtain ⟨hne,hxa⟩ := Finset.mem_erase.mp hx
    have hxHi := lt_of_le_of_ne (Finset.le_max' _ _ hxa) hne
    have hxLo : lo ≤ x := Finset.min'_le _ _ hxa
    have hlt : lo < x+d := hxLo.trans_lt (lt_add_of_pos_right x hd)
    exact Finset.mem_erase.mpr ⟨hlt.ne',hShift x hxa hxHi⟩
  have hCards : ((A.erase hi).map f).card = (A.erase lo).card := by
    rw [Finset.card_map, Finset.card_erase_of_mem (Finset.max'_mem A hA),
      Finset.card_erase_of_mem (Finset.min'_mem A hA)]
  have hEq := Finset.eq_of_subset_of_card_le hSub hCards.ge
  have hY : y ∈ (A.erase hi).map f := hEq.symm ▸ Finset.mem_erase.mpr ⟨hy',hy⟩
  obtain ⟨x,hx,hxy⟩ := Finset.mem_map.mp hY
  exact ⟨x,(Finset.mem_erase.mp hx).2,hxy⟩

private theorem sumset_shift_progression {G : Type*} [AddCommGroup G] [LinearOrder G]
    [IsOrderedAddMonoid G] [DecidableEq G] {A : Finset G}
    (hA : A.Nonempty) {d : G} (hd : 0 < d)
    (hShift : ∀ x ∈ A, x < A.max' hA → x+d ∈ A) :
    ∀ i : Fin A.card, A.orderEmbOfFin rfl i = A.min' hA+i.val • d := by
  let f := A.orderEmbOfFin (rfl : A.card = A.card)
  have hm (i : Fin A.card) : f i ∈ A := Finset.orderEmbOfFin_mem _ _ _
  have hSurj (x : G) (hx : x ∈ A) : ∃ i : Fin A.card, f i = x := by
    have hRange : Set.range f = A := Finset.range_orderEmbOfFin _ _
    exact (Set.ext_iff.mp hRange x).mpr (show x ∈ (A : Set G) from hx)
  have hStep (n : ℕ) (hn : n+1 < A.card) :
      f ⟨n+1,hn⟩ = f ⟨n,by omega⟩+d := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      let i : Fin A.card := ⟨n,by omega⟩
      let j : Fin A.card := ⟨n+1,hn⟩
      change f j = f i+d
      have hij : j.val = i.val+1 := rfl
      have hlt : i < j := by change n < n+1; omega
      have hMin : A.min' hA ≠ f j :=
        (lt_of_le_of_lt (Finset.min'_le _ _ (hm i)) (f.strictMono hlt)).ne
      obtain ⟨x,hx,hEq⟩ := sumset_shift_predecessor hA hd hShift (hm j) hMin.symm
      obtain ⟨v,hv⟩ := hSurj x hx
      have hV : v < j := by
        apply f.lt_iff_lt.mp
        calc
          f v = x := hv
          _ < x+d := lt_add_of_pos_right _ hd
          _ = f j := hEq
      have hvle : v.val ≤ n := by
        change v.val < n+1 at hV
        omega
      by_cases he : v.val = n
      · have hv' : v = i := Fin.ext he
        exact hEq.symm.trans (congrArg (fun t => t+d) (hv.symm.trans (congrArg f hv')))
      · have hvlt : v.val < n := lt_of_le_of_ne hvle he
        have hInside : v.val+1 < A.card := by omega
        have hPrev := ih v.val hvlt hInside
        have hSame : f ⟨v.val+1,hInside⟩ = f j := hPrev.trans
          ((congrArg (fun t => t+d) hv).trans hEq)
        have hIndex := congrArg Fin.val (f.injective hSame)
        change v.val+1 = n+1 at hIndex
        omega
  intro i
  have hRec (n : ℕ) (hn : n < A.card) :
      f ⟨n,hn⟩ = A.min' hA+n • d := by
    induction n with
    | zero => simpa [f] using Finset.orderEmbOfFin_zero (rfl : A.card = A.card) hn
    | succ n ih =>
      rw [hStep n hn, ih (by omega), succ_nsmul, add_assoc]
  exact hRec i.val i.isLt

private theorem triple_card_progression_upper {G : Type*} [AddCommGroup G] [LinearOrder G]
    [IsOrderedAddMonoid G] {A : Finset G} (hA : A.Nonempty) (d : G)
    (hProgression : ∀ i : Fin A.card, A.orderEmbOfFin rfl i = A.min' hA+i.val • d) :
    ((A+A)+A).card ≤ 3*A.card-2 := by
  let lo := A.min' hA
  let f (n : ℕ) := lo+lo+lo+n • d
  have hRep (x : G) (hx : x ∈ A) : ∃ i : Fin A.card, x = lo+i.val • d := by
    obtain ⟨i,hi⟩ := show x ∈ Set.range (A.orderEmbOfFin rfl) by
      rwa [Finset.range_orderEmbOfFin]
    exact ⟨i,hi.symm.trans (hProgression i)⟩
  have hSubset : (A+A)+A ⊆ (Finset.range (3*A.card-2)).image f := by
    intro x hx
    obtain ⟨y,hy,z,hz,rfl⟩ := Finset.mem_add.mp hx
    obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_add.mp hy
    obtain ⟨i,rfl⟩ := hRep a ha
    obtain ⟨j,rfl⟩ := hRep b hb
    obtain ⟨k,rfl⟩ := hRep z hz
    refine Finset.mem_image.mpr ⟨i.val+j.val+k.val, Finset.mem_range.mpr ?_, ?_⟩
    · have hi := i.isLt
      have hj := j.isLt
      have hk := k.isLt
      omega
    · simp only [f, add_nsmul]
      ac_rfl
  exact (Finset.card_le_card hSubset).trans (Finset.card_image_le.trans_eq (Finset.card_range _))

private theorem minimal_sumset_progression {G : Type*} [AddCommGroup G] [LinearOrder G]
    [IsOrderedAddMonoid G] {A B : Finset G} (hA : A.Nonempty) (hB : 1 < B.card)
    (hCard : (A+B).card = A.card+B.card-1) :
    ∃ d : G, 0 < d ∧
      ∀ i : Fin A.card, A.orderEmbOfFin rfl i = A.min' hA+i.val • d := by
  have hn : 0 < B.card := by omega
  have hNonempty : B.Nonempty := Finset.card_pos.mp hn
  let b₁ := B.orderEmbOfFin (rfl : B.card = B.card) ⟨1,hB⟩
  have hb₁ : b₁ ∈ B := Finset.orderEmbOfFin_mem _ _ _
  have hZero := Finset.orderEmbOfFin_zero (s := B) (rfl : B.card = B.card) hn
  have hPos : B.min' hNonempty < b₁ := by
    rw [← hZero]
    exact (B.orderEmbOfFin rfl).strictMono (show (⟨0,hn⟩ : Fin B.card) < ⟨1,hB⟩ from Nat.zero_lt_one)
  have hNext (b : G) (hb : b ∈ B) (hb' : b < b₁) : b = B.min' hNonempty := by
    obtain ⟨j,hj⟩ := show b ∈ Set.range (B.orderEmbOfFin rfl) by
      rwa [Finset.range_orderEmbOfFin]
    have hj' : j.val < 1 := (B.orderEmbOfFin rfl).lt_iff_lt.mp (hj.symm ▸ hb')
    have he : j = ⟨0,hn⟩ := Fin.ext (Nat.lt_one_iff.mp hj')
    rw [← hj,he,hZero]
  let d := b₁-B.min' hNonempty
  have hd : 0 < d := sub_pos.mpr hPos
  exact ⟨d,hd,sumset_shift_progression hA hd
    (fun _ ha ha' => sumset_staircase_shift hA hNonempty hCard hb₁ hPos hNext ha ha')⟩

private theorem triple_card_excludes_successor {G : Type*} [AddCommGroup G] [LinearOrder G]
    [IsOrderedAddMonoid G] (A : Finset G) (hA : 2 ≤ A.card) :
    ((A+A)+A).card ≠ 3*A.card-1 := by
  intro h
  have hn : A.Nonempty := Finset.card_pos.mp (by omega)
  have hDouble : (A+A).Nonempty := hn.add hn
  have hLow := cauchy_davenport_add_of_linearOrder_isCancelAdd hn hn
  have hHigh := cauchy_davenport_add_of_linearOrder_isCancelAdd hDouble hn
  have hCases : (A+A).card = 2*A.card-1 ∨ (A+A).card = 2*A.card := by omega
  have hP : ∃ d : G, 0 < d ∧
      ∀ i : Fin A.card, A.orderEmbOfFin rfl i = A.min' hn+i.val • d := by
    rcases hCases with hEq | hEq
    · exact minimal_sumset_progression (B := A) hn (by omega) (by omega)
    · have hEq' : (A+(A+A)).card = A.card+(A+A).card-1 := by
        rw [← add_assoc, h]
        omega
      exact minimal_sumset_progression hn (by omega) hEq'
  obtain ⟨d,_,hd⟩ := hP
  have hU := triple_card_progression_upper hn d hd
  omega

private theorem nat_interval_sum (a b c d : ℕ) (hab : a ≤ b) (hcd : c ≤ d) :
    Finset.Icc a b + Finset.Icc c d = Finset.Icc (a+c) (b+d) := by
  ext n
  constructor
  · intro hn
    obtain ⟨x,hx,y,hy,rfl⟩ := Finset.mem_add.mp hn
    obtain ⟨ha,hb⟩ := Finset.mem_Icc.mp hx
    obtain ⟨hc,hd⟩ := Finset.mem_Icc.mp hy
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro hn
    obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hn
    let x := max a (n-d)
    have hxlo : a ≤ x := le_max_left _ _
    have hxhi : x ≤ b := max_le hab (by omega)
    have hxc : x+c ≤ n := by
      dsimp [x]
      rw [← max_add_add_right]
      exact max_le hl (by omega)
    have hxd : n ≤ x+d := by
      have hd' : n-d ≤ x := le_max_right _ _
      omega
    exact Finset.mem_add.mpr ⟨x,Finset.mem_Icc.mpr ⟨hxlo,hxhi⟩,
      n-x,Finset.mem_Icc.mpr ⟨by omega,by omega⟩,by omega⟩

private theorem triple_minimum_constructed (k : ℕ) (hk : 0 < k) :
    ∃ A : Finset ℕ, A.card = k ∧ ((A+A)+A).card = 3*k-2 := by
  refine ⟨Finset.Icc 0 (k-1), ?_, ?_⟩
  · rw [Nat.card_Icc]
    omega
  · rw [nat_interval_sum 0 (k-1) 0 (k-1) (Nat.zero_le _) (Nat.zero_le _)]
    simp only [Nat.zero_add]
    rw [nat_interval_sum 0 (k-1+(k-1)) 0 (k-1) (Nat.zero_le _) (Nat.zero_le _), Nat.card_Icc]
    omega

private theorem double_insert_union (A : Finset ℕ) (x : ℕ) :
    insert x A + insert x A = ((A+A) ∪ ({x}+A)) ∪ {x+x} := by
  simp only [← Finset.singleton_union]
  simp only [Finset.union_add, Finset.add_union, Finset.singleton_add_singleton]
  rw [add_comm A {x}]
  ext n
  simp only [Finset.mem_union]
  tauto

private theorem triple_insert_union (A : Finset ℕ) (x : ℕ) :
    (insert x A + insert x A) + insert x A =
      (((A+A)+A) ∪ ({x}+(A+A))) ∪ (({x+x}+A) ∪ {x+x+x}) := by
  rw [double_insert_union, ← Finset.singleton_union]
  simp only [Finset.union_add, Finset.add_union, Finset.singleton_add_singleton]
  have h₁ : (A+A)+{x} = {x}+(A+A) := add_comm _ _
  have h₂ : ({x}+A)+{x} = {x+x}+A := by
    rw [add_comm ({x}+A), ← add_assoc, Finset.singleton_add_singleton]
  rw [h₁,h₂,add_assoc {x} A A]
  simp only [Finset.singleton_add_singleton, add_assoc]
  ext n
  simp only [Finset.mem_union]
  tauto

private theorem double_bound {A : Finset ℕ} {d : ℕ} (hA : ∀ a ∈ A, a ≤ d)
    {n : ℕ} (hn : n ∈ A+A) : n ≤ 2*d := by
  obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_add.mp hn
  have h₁ := hA a ha
  have h₂ := hA b hb
  omega

private theorem triple_bound {A : Finset ℕ} {d : ℕ} (hA : ∀ a ∈ A, a ≤ d)
    {n : ℕ} (hn : n ∈ (A+A)+A) : n ≤ 3*d := by
  obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_add.mp hn
  have h₁ := double_bound hA ha
  have h₂ := hA b hb
  omega

private theorem singleton_add_mem_nat {A : Finset ℕ} {x n : ℕ} :
    n ∈ ({x} : Finset ℕ)+A ↔ ∃ a ∈ A, x+a=n := by
  constructor
  · intro h
    obtain ⟨b,hb,a,ha,he⟩ := Finset.mem_add.mp h
    exact ⟨a,ha,(Finset.mem_singleton.mp hb) ▸ he⟩
  · rintro ⟨a,ha,rfl⟩
    exact Finset.add_mem_add (Finset.mem_singleton_self _) ha

private theorem far_insert_cards {A : Finset ℕ} {d x : ℕ} (hd : 0 < d)
    (hA : ∀ a ∈ A, a ≤ d) (h₀ : 0 ∈ A) (h₁ : d ∈ A) (hx : 3*d ≤ x) :
    (insert x A).card = A.card+1 ∧
    (insert x A + insert x A).card = (A+A).card+A.card+1 ∧
    ((insert x A + insert x A)+insert x A).card =
      ((A+A)+A).card + (A+A).card + A.card+1 - (if x=3*d then 1 else 0) := by
  have hxNot : x ∉ A := fun h => by have := hA x h; omega
  refine ⟨Finset.card_insert_of_notMem hxNot, ?_, ?_⟩
  · rw [double_insert_union]
    have hD₁ : Disjoint (A+A) ({x}+A) := by
      apply Finset.disjoint_left.mpr
      intro a ha hb
      obtain ⟨b,_,he⟩ := singleton_add_mem_nat.mp hb
      have hbnd := double_bound hA ha
      omega
    have hD₂ : Disjoint ((A+A) ∪ ({x}+A)) ({x+x} : Finset ℕ) := by
      apply Finset.disjoint_left.mpr
      intro a ha hb
      have he := Finset.mem_singleton.mp hb
      subst a
      rcases Finset.mem_union.mp ha with h | h
      · have := double_bound hA h
        omega
      · obtain ⟨b,hb,he⟩ := singleton_add_mem_nat.mp h
        have := hA b hb
        omega
    rw [Finset.card_union_of_disjoint hD₂, Finset.card_union_of_disjoint hD₁,
      Finset.card_singleton_add, Finset.card_singleton]
  · rw [triple_insert_union]
    have hAB : (((A+A)+A) ∩ ({x}+(A+A))).card = if x=3*d then 1 else 0 := by
      have hOnly (a : ℕ) (ha : a ∈ ((A+A)+A) ∩ ({x}+(A+A))) : a=x ∧ x=3*d := by
        obtain ⟨hleft,hright⟩ := Finset.mem_inter.mp ha
        obtain ⟨b,_,he⟩ := singleton_add_mem_nat.mp hright
        have := triple_bound hA hleft
        omega
      by_cases he : x=3*d
      · have hInter : (((A+A)+A) ∩ ({x}+(A+A))) = {x} := by
          ext a
          constructor
          · intro ha
            exact Finset.mem_singleton.mpr (hOnly a ha).1
          · intro ha
            have ha' := Finset.mem_singleton.mp ha
            subst a
            refine Finset.mem_inter.mpr ⟨?_, ?_⟩
            · rw [he, show 3*d = d+d+d by omega]
              exact Finset.add_mem_add (Finset.add_mem_add h₁ h₁) h₁
            · exact singleton_add_mem_nat.mpr ⟨0,by simpa using Finset.add_mem_add h₀ h₀,by simp⟩
        rw [hInter, if_pos he, Finset.card_singleton]
      · have hEmpty : (((A+A)+A) ∩ ({x}+(A+A))) = ∅ :=
          Finset.eq_empty_iff_forall_notMem.mpr (fun a ha => he (hOnly a ha).2)
        simp [hEmpty,he]
    have hD₁ : Disjoint ({x+x}+A) ({x+x+x} : Finset ℕ) := by
      apply Finset.disjoint_left.mpr
      intro a ha hb
      obtain ⟨b,hb',he⟩ := singleton_add_mem_nat.mp ha
      have he' := Finset.mem_singleton.mp hb
      have := hA b hb'
      omega
    have hD₂ : Disjoint ((((A+A)+A) ∪ ({x}+(A+A)))) (({x+x}+A) ∪ {x+x+x}) := by
      apply Finset.disjoint_left.mpr
      intro a hLeft hRight
      have hL : a ≤ x+2*d := by
        rcases Finset.mem_union.mp hLeft with h | h
        · have := triple_bound hA h
          omega
        · obtain ⟨b,hb,he⟩ := singleton_add_mem_nat.mp h
          have := double_bound hA hb
          omega
      have hR : x+x ≤ a := by
        rcases Finset.mem_union.mp hRight with h | h
        · obtain ⟨b,_,he⟩ := singleton_add_mem_nat.mp h
          omega
        · have := Finset.mem_singleton.mp h
          omega
      omega
    have hSum := Finset.card_union_add_card_inter ((A+A)+A) ({x}+(A+A))
    rw [hAB, Finset.card_singleton_add] at hSum
    rw [Finset.card_union_of_disjoint hD₂, Finset.card_union_of_disjoint hD₁,
      Finset.card_singleton_add, Finset.card_singleton]
    omega

private def tripleSizes (A : Finset ℕ) : ℕ × ℕ :=
  ((A+A).card, ((A+A)+A).card)

private def tripleVertex (k : ℕ) := {u : ℕ × ℕ // ∃ A : Finset ℕ, A.card = k ∧ tripleSizes A = u}

private def tripleNear {k : ℕ} (u v : tripleVertex k) : Prop :=
  u.val.1 ≤ v.val.1+1 ∧ v.val.1 ≤ u.val.1+1 ∧
    u.val.2 ≤ v.val.2+1 ∧ v.val.2 ≤ u.val.2+1

private theorem triple_path_intermediate {k : ℕ} {u v : tripleVertex k} {z : ℕ}
    (hPath : Relation.ReflTransGen tripleNear u v)
    (hLower : u.val.2 ≤ z) (hUpper : z ≤ v.val.2) :
    ∃ A : Finset ℕ, A.card = k ∧ ((A+A)+A).card = z := by
  induction hPath with
  | refl =>
    obtain ⟨A,hA,hSizes⟩ := u.property
    exact ⟨A,hA,(congrArg Prod.snd hSizes).trans (by omega)⟩
  | @tail v w _ hEdge ih =>
    by_cases hv : z ≤ v.val.2
    · exact ih hv
    · obtain ⟨A,hA,hSizes⟩ := w.property
      have hOne := hEdge.2.2.2
      exact ⟨A,hA,(congrArg Prod.snd hSizes).trans (by omega)⟩

private theorem triple_normalize (A : Finset ℕ) (hA : 2 ≤ A.card) :
    ∃ B : Finset ℕ, ∃ d : ℕ, B.card = A.card ∧ tripleSizes B = tripleSizes A ∧
      0 < d ∧ 0 ∈ B ∧ d ∈ B ∧ ∀ x ∈ B, x ≤ d := by
  have hAn : A.Nonempty := Finset.card_pos.mp (by omega)
  let m := A.min' hAn
  let B := A.image fun x => x-m
  have hmin : m ∈ A := Finset.min'_mem _ _
  have hTrans : ({m} : Finset ℕ)+B = A := by
    ext x
    rw [singleton_add_mem_nat]
    constructor
    · rintro ⟨y,hy,he⟩
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hy
      have hmz : m ≤ z := Finset.min'_le _ _ hz
      have hzEq : z = x := by omega
      exact hzEq ▸ hz
    · intro hx
      have hmx : m ≤ x := Finset.min'_le _ _ hx
      exact ⟨x-m,Finset.mem_image.mpr ⟨x,hx,rfl⟩,by omega⟩
  have hSize : B.card = A.card := (Finset.card_singleton_add m B).symm.trans (congrArg Finset.card hTrans)
  have hTwo : (({m}:Finset ℕ)+B)+(({m}:Finset ℕ)+B) = {m+m}+(B+B) := by
    rw [← Finset.singleton_add_singleton]
    ac_rfl
  have hThree : ({m+m}:Finset ℕ)+(B+B)+(({m}:Finset ℕ)+B) = {m+m+m}+((B+B)+B) := by
    rw [← Finset.singleton_add_singleton]
    ac_rfl
  have hSizes : tripleSizes B = tripleSizes A := by
    unfold tripleSizes
    rw [← hTrans, hTwo, hThree, Finset.card_singleton_add, Finset.card_singleton_add]
  have hZero : 0 ∈ B := Finset.mem_image.mpr ⟨m,hmin,Nat.sub_self _⟩
  have hBn : B.Nonempty := ⟨0,hZero⟩
  let d := B.max' hBn
  have hd : 0 < d := by
    by_contra! hn
    have hSub : B ⊆ {0} := by
      intro x hx
      have hl : x ≤ d := Finset.le_max' _ _ hx
      exact Finset.mem_singleton.mpr (by omega)
    have hs := Finset.card_le_card hSub
    simp only [Finset.card_singleton, hSize] at hs
    omega
  exact ⟨B,d,hSize,hSizes,hd,hZero,Finset.max'_mem _ _,fun _ h => Finset.le_max' _ _ h⟩

private def tripleLiftPoint (k : ℕ) (low : Bool) (u : ℕ × ℕ) : ℕ × ℕ :=
  (u.1+k+1, u.2+u.1+k+1-(if low then 1 else 0))

private def tripleLift {k : ℕ} (hk : 2 ≤ k) (low : Bool) (u : tripleVertex k) :
    tripleVertex (k+1) := by
  refine ⟨tripleLiftPoint k low u.val, ?_⟩
  obtain ⟨A,hA,hu⟩ := u.property
  obtain ⟨B,d,hB,hSame,hd,hZero,hMax,hBound⟩ := triple_normalize A (by omega)
  let x := 3*d+(if low then 0 else 1)
  have hFar : 3*d ≤ x := Nat.le_add_right _ _
  obtain ⟨hCard,hDouble,hTriple⟩ := far_insert_cards hd hBound hZero hMax hFar
  have hSize : tripleSizes B = u.val := hSame.trans hu
  have hFirst : (B+B).card = u.val.1 := congrArg Prod.fst hSize
  have hSecond : ((B+B)+B).card = u.val.2 := congrArg Prod.snd hSize
  refine ⟨insert x B, by omega, Prod.ext ?_ ?_⟩
  · change (insert x B+insert x B).card = u.val.1+k+1
    omega
  · change ((insert x B+insert x B)+insert x B).card =
      u.val.2+u.val.1+k+1-(if low then 1 else 0)
    cases low <;> simp [x] at hTriple ⊢ <;> omega

private theorem triple_lift_edge {k : ℕ} (hk : 2 ≤ k) {u v : tripleVertex k}
    (h : tripleNear u v) :
    Relation.ReflTransGen tripleNear (tripleLift hk false u) (tripleLift hk false v) := by
  have hU : tripleNear (tripleLift hk false u) (tripleLift hk true u) := by
    change tripleNear (k := k+1) _ _
    simp only [tripleNear, tripleLift, tripleLiftPoint, Bool.false_eq_true, if_false, if_true]
    omega
  have hV : tripleNear (tripleLift hk true v) (tripleLift hk false v) := by
    change tripleNear (k := k+1) _ _
    simp only [tripleNear, tripleLift, tripleLiftPoint, Bool.false_eq_true, if_false, if_true]
    omega
  have h' : u.val.1 ≤ v.val.1+1 ∧ v.val.1 ≤ u.val.1+1 ∧
      u.val.2 ≤ v.val.2+1 ∧ v.val.2 ≤ u.val.2+1 := h
  let x := u.val.1+u.val.2
  let y := v.val.1+v.val.2
  by_cases hLeft : x+1 < y
  · have hCross : tripleNear (tripleLift hk false u) (tripleLift hk true v) := by
      simp only [tripleNear, tripleLift, tripleLiftPoint, Bool.false_eq_true, if_false, if_true]
      dsimp [x,y] at hLeft
      omega
    exact (Relation.ReflTransGen.single hCross).tail hV
  · by_cases hRight : y+1 < x
    · have hCross : tripleNear (tripleLift hk true u) (tripleLift hk false v) := by
        simp only [tripleNear, tripleLift, tripleLiftPoint, Bool.false_eq_true, if_false, if_true]
        dsimp [x,y] at hRight
        omega
      exact (Relation.ReflTransGen.single hU).tail hCross
    · apply Relation.ReflTransGen.single
      simp only [tripleNear, tripleLift, tripleLiftPoint, Bool.false_eq_true, if_false]
      dsimp [x,y] at hLeft hRight
      omega

private theorem singleton_add_interval (x a b : ℕ) (hab : a ≤ b) :
    ({x}:Finset ℕ)+Finset.Icc a b = Finset.Icc (x+a) (x+b) := by
  rw [show ({x}:Finset ℕ) = Finset.Icc x x by simp]
  exact nat_interval_sum _ _ _ _ le_rfl hab

private theorem interval_union_connected {a b c d : ℕ}
    (hac : a ≤ c) (hbd : b ≤ d) (hgap : c ≤ b+1)
    (hab : a ≤ b) (hcd : c ≤ d) :
    Finset.Icc a b ∪ Finset.Icc c d = Finset.Icc a d := by
  ext x
  simp only [Finset.mem_union,Finset.mem_Icc]
  omega

private def tripleCoreA (d : ℕ) : Finset ℕ := insert 0 (Finset.Icc 2 d)

private theorem tripleCoreA_double (d : ℕ) (hd : 3 ≤ d) :
    tripleCoreA d+tripleCoreA d = tripleCoreA (2*d) := by
  unfold tripleCoreA
  simp only [← Finset.singleton_union, Finset.union_add, Finset.add_union,
    Finset.singleton_add_singleton, Nat.zero_add]
  rw [show Finset.Icc 2 d+{0} = Finset.Icc 2 d by
      rw [add_comm, singleton_add_interval 0 2 d (by omega)]
      simp,
    singleton_add_interval 0 2 d (by omega),
    nat_interval_sum 2 d 2 d (by omega) (by omega)]
  ext n
  simp only [Finset.mem_union,Finset.mem_singleton,Finset.mem_Icc]
  omega

private theorem tripleCoreA_triple (d : ℕ) (hd : 3 ≤ d) :
    (tripleCoreA d+tripleCoreA d)+tripleCoreA d = tripleCoreA (3*d) := by
  rw [tripleCoreA_double d hd]
  unfold tripleCoreA
  simp only [← Finset.singleton_union, Finset.union_add, Finset.add_union,
    Finset.singleton_add_singleton, Nat.zero_add]
  rw [show Finset.Icc 2 (2*d)+{0} = Finset.Icc 2 (2*d) by
      rw [add_comm, singleton_add_interval 0 2 (2*d) (by omega)]
      simp,
    singleton_add_interval 0 2 d (by omega),
    nat_interval_sum 2 (2*d) 2 d (by omega) (by omega)]
  ext n
  simp only [Finset.mem_union,Finset.mem_singleton,Finset.mem_Icc]
  omega



private def tripleBaseVertex0 : tripleVertex 6 :=
  ⟨(12, 18), ⟨{0, 2, 3, 4, 5, 6}, by decide +kernel, by decide +kernel⟩⟩

private def tripleBaseVertex1 : tripleVertex 6 :=
  ⟨(13, 19), ⟨{0, 1, 3, 4, 5, 6}, by decide +kernel, by decide +kernel⟩⟩

private def tripleBaseVertex2 : tripleVertex 6 :=
  ⟨(13, 20), ⟨{0, 2, 3, 4, 5, 7}, by decide +kernel, by decide +kernel⟩⟩

private def tripleBaseVertex3 : tripleVertex 6 :=
  ⟨(14, 21), ⟨{0, 1, 3, 4, 5, 7}, by decide +kernel, by decide +kernel⟩⟩

private def tripleBaseVertex4 : tripleVertex 6 :=
  ⟨(14, 22), ⟨{0, 2, 3, 4, 5, 8}, by decide +kernel, by decide +kernel⟩⟩

private def tripleBaseVertex5 : tripleVertex 6 :=
  ⟨(15, 23), ⟨{0, 1, 3, 4, 5, 8}, by decide +kernel, by decide +kernel⟩⟩

private def tripleBaseVertex6 : tripleVertex 6 :=
  ⟨(15, 24), ⟨{0, 1, 3, 4, 5, 9}, by decide +kernel, by decide +kernel⟩⟩

private def tripleBaseVertex7 : tripleVertex 6 :=
  ⟨(15, 25), ⟨{0, 2, 3, 4, 5, 10}, by decide +kernel, by decide +kernel⟩⟩

private def tripleBaseVertex8 : tripleVertex 6 :=
  ⟨(16, 26), ⟨{0, 1, 3, 4, 5, 10}, by decide +kernel, by decide +kernel⟩⟩

private def tripleBaseVertex9 : tripleVertex 6 :=
  ⟨(16, 27), ⟨{0, 2, 3, 4, 5, 11}, by decide +kernel, by decide +kernel⟩⟩

private def tripleBaseVertex10 : tripleVertex 6 :=
  ⟨(16, 28), ⟨{0, 2, 3, 4, 5, 12}, by decide +kernel, by decide +kernel⟩⟩

private def tripleBaseVertex11 : tripleVertex 6 :=
  ⟨(16, 29), ⟨{0, 2, 3, 4, 5, 13}, by decide +kernel, by decide +kernel⟩⟩

private def tripleBaseVertex12 : tripleVertex 6 :=
  ⟨(16, 30), ⟨{0, 2, 3, 4, 5, 15}, by decide +kernel, by decide +kernel⟩⟩

private def tripleBaseVertex13 : tripleVertex 6 :=
  ⟨(16, 31), ⟨{0, 2, 3, 4, 5, 16}, by decide +kernel, by decide +kernel⟩⟩

private def tripleBaseVertex14 : tripleVertex 6 :=
  ⟨(17, 32), ⟨{0, 1, 3, 4, 5, 15}, by decide +kernel, by decide +kernel⟩⟩

private def tripleBaseVertex15 : tripleVertex 6 :=
  ⟨(17, 33), ⟨{0, 2, 3, 4, 6, 18}, by decide +kernel, by decide +kernel⟩⟩

private def tripleBaseVertex16 : tripleVertex 6 :=
  ⟨(17, 34), ⟨{0, 2, 3, 4, 6, 19}, by decide +kernel, by decide +kernel⟩⟩

private def tripleBaseVertex17 : tripleVertex 6 :=
  ⟨(18, 35), ⟨{0, 1, 3, 4, 6, 18}, by decide +kernel, by decide +kernel⟩⟩

private def tripleBaseVertex18 : tripleVertex 6 :=
  ⟨(18, 36), ⟨{0, 1, 3, 4, 7, 21}, by decide +kernel, by decide +kernel⟩⟩

private def tripleBaseVertex19 : tripleVertex 6 :=
  ⟨(18, 37), ⟨{0, 2, 3, 4, 8, 24}, by decide +kernel, by decide +kernel⟩⟩

private def tripleBaseVertex20 : tripleVertex 6 :=
  ⟨(18, 38), ⟨{0, 2, 3, 4, 8, 25}, by decide +kernel, by decide +kernel⟩⟩

private def tripleBaseVertex21 : tripleVertex 6 :=
  ⟨(19, 39), ⟨{0, 1, 3, 4, 8, 24}, by decide +kernel, by decide +kernel⟩⟩

private def tripleBaseVertex22 : tripleVertex 6 :=
  ⟨(19, 40), ⟨{0, 2, 3, 4, 9, 27}, by decide +kernel, by decide +kernel⟩⟩

private def tripleBaseVertex23 : tripleVertex 6 :=
  ⟨(19, 41), ⟨{0, 2, 3, 4, 10, 30}, by decide +kernel, by decide +kernel⟩⟩

private def tripleBaseVertex24 : tripleVertex 6 :=
  ⟨(19, 42), ⟨{0, 2, 3, 4, 12, 36}, by decide +kernel, by decide +kernel⟩⟩

private def tripleBaseVertex25 : tripleVertex 6 :=
  ⟨(19, 43), ⟨{0, 2, 3, 4, 13, 39}, by decide +kernel, by decide +kernel⟩⟩

private def tripleBaseVertex26 : tripleVertex 6 :=
  ⟨(19, 44), ⟨{0, 2, 3, 4, 13, 40}, by decide +kernel, by decide +kernel⟩⟩

private def tripleBaseVertex27 : tripleVertex 6 :=
  ⟨(20, 45), ⟨{0, 1, 3, 4, 12, 36}, by decide +kernel, by decide +kernel⟩⟩

private def tripleBaseVertex28 : tripleVertex 6 :=
  ⟨(20, 46), ⟨{0, 1, 3, 5, 15, 45}, by decide +kernel, by decide +kernel⟩⟩

private def tripleBaseVertex29 : tripleVertex 6 :=
  ⟨(20, 47), ⟨{0, 1, 3, 6, 18, 54}, by decide +kernel, by decide +kernel⟩⟩

private def tripleBaseVertex30 : tripleVertex 6 :=
  ⟨(20, 48), ⟨{0, 1, 4, 5, 15, 45}, by decide +kernel, by decide +kernel⟩⟩

private def tripleBaseVertex31 : tripleVertex 6 :=
  ⟨(20, 49), ⟨{0, 1, 4, 5, 16, 48}, by decide +kernel, by decide +kernel⟩⟩

private def tripleBaseVertex32 : tripleVertex 6 :=
  ⟨(20, 50), ⟨{0, 1, 4, 5, 16, 49}, by decide +kernel, by decide +kernel⟩⟩

private def tripleBaseVertex33 : tripleVertex 6 :=
  ⟨(21, 51), ⟨{0, 2, 3, 7, 21, 63}, by decide +kernel, by decide +kernel⟩⟩

private def tripleBaseVertex34 : tripleVertex 6 :=
  ⟨(21, 52), ⟨{0, 1, 3, 9, 27, 81}, by decide +kernel, by decide +kernel⟩⟩

private def tripleBaseVertex35 : tripleVertex 6 :=
  ⟨(21, 53), ⟨{0, 1, 4, 12, 36, 108}, by decide +kernel, by decide +kernel⟩⟩

private def tripleBaseVertex36 : tripleVertex 6 :=
  ⟨(21, 54), ⟨{0, 1, 4, 13, 39, 117}, by decide +kernel, by decide +kernel⟩⟩

private def tripleBaseVertex37 : tripleVertex 6 :=
  ⟨(21, 55), ⟨{0, 1, 4, 13, 40, 120}, by decide +kernel, by decide +kernel⟩⟩

private def tripleBaseVertex38 : tripleVertex 6 :=
  ⟨(21, 56), ⟨{0, 1, 4, 13, 40, 121}, by decide +kernel, by decide +kernel⟩⟩

private theorem tripleBaseSegment0 :
    Relation.ReflTransGen tripleNear tripleBaseVertex0 tripleBaseVertex8 := by
  have edge0 : tripleNear tripleBaseVertex0 tripleBaseVertex1 := by
    unfold tripleNear
    decide +kernel
  have edge1 : tripleNear tripleBaseVertex1 tripleBaseVertex2 := by
    unfold tripleNear
    decide +kernel
  have edge2 : tripleNear tripleBaseVertex2 tripleBaseVertex3 := by
    unfold tripleNear
    decide +kernel
  have edge3 : tripleNear tripleBaseVertex3 tripleBaseVertex4 := by
    unfold tripleNear
    decide +kernel
  have edge4 : tripleNear tripleBaseVertex4 tripleBaseVertex5 := by
    unfold tripleNear
    decide +kernel
  have edge5 : tripleNear tripleBaseVertex5 tripleBaseVertex6 := by
    unfold tripleNear
    decide +kernel
  have edge6 : tripleNear tripleBaseVertex6 tripleBaseVertex7 := by
    unfold tripleNear
    decide +kernel
  have edge7 : tripleNear tripleBaseVertex7 tripleBaseVertex8 := by
    unfold tripleNear
    decide +kernel
  exact ((((((((Relation.ReflTransGen.single (r := tripleNear) edge0).tail edge1).tail edge2).tail edge3).tail edge4).tail edge5).tail edge6).tail edge7)

private theorem tripleBaseSegment8 :
    Relation.ReflTransGen tripleNear tripleBaseVertex8 tripleBaseVertex16 := by
  have edge8 : tripleNear tripleBaseVertex8 tripleBaseVertex9 := by
    unfold tripleNear
    decide +kernel
  have edge9 : tripleNear tripleBaseVertex9 tripleBaseVertex10 := by
    unfold tripleNear
    decide +kernel
  have edge10 : tripleNear tripleBaseVertex10 tripleBaseVertex11 := by
    unfold tripleNear
    decide +kernel
  have edge11 : tripleNear tripleBaseVertex11 tripleBaseVertex12 := by
    unfold tripleNear
    decide +kernel
  have edge12 : tripleNear tripleBaseVertex12 tripleBaseVertex13 := by
    unfold tripleNear
    decide +kernel
  have edge13 : tripleNear tripleBaseVertex13 tripleBaseVertex14 := by
    unfold tripleNear
    decide +kernel
  have edge14 : tripleNear tripleBaseVertex14 tripleBaseVertex15 := by
    unfold tripleNear
    decide +kernel
  have edge15 : tripleNear tripleBaseVertex15 tripleBaseVertex16 := by
    unfold tripleNear
    decide +kernel
  exact ((((((((Relation.ReflTransGen.single (r := tripleNear) edge8).tail edge9).tail edge10).tail edge11).tail edge12).tail edge13).tail edge14).tail edge15)

private theorem tripleBaseSegment16 :
    Relation.ReflTransGen tripleNear tripleBaseVertex16 tripleBaseVertex24 := by
  have edge16 : tripleNear tripleBaseVertex16 tripleBaseVertex17 := by
    unfold tripleNear
    decide +kernel
  have edge17 : tripleNear tripleBaseVertex17 tripleBaseVertex18 := by
    unfold tripleNear
    decide +kernel
  have edge18 : tripleNear tripleBaseVertex18 tripleBaseVertex19 := by
    unfold tripleNear
    decide +kernel
  have edge19 : tripleNear tripleBaseVertex19 tripleBaseVertex20 := by
    unfold tripleNear
    decide +kernel
  have edge20 : tripleNear tripleBaseVertex20 tripleBaseVertex21 := by
    unfold tripleNear
    decide +kernel
  have edge21 : tripleNear tripleBaseVertex21 tripleBaseVertex22 := by
    unfold tripleNear
    decide +kernel
  have edge22 : tripleNear tripleBaseVertex22 tripleBaseVertex23 := by
    unfold tripleNear
    decide +kernel
  have edge23 : tripleNear tripleBaseVertex23 tripleBaseVertex24 := by
    unfold tripleNear
    decide +kernel
  exact ((((((((Relation.ReflTransGen.single (r := tripleNear) edge16).tail edge17).tail edge18).tail edge19).tail edge20).tail edge21).tail edge22).tail edge23)

private theorem tripleBaseSegment24 :
    Relation.ReflTransGen tripleNear tripleBaseVertex24 tripleBaseVertex32 := by
  have edge24 : tripleNear tripleBaseVertex24 tripleBaseVertex25 := by
    unfold tripleNear
    decide +kernel
  have edge25 : tripleNear tripleBaseVertex25 tripleBaseVertex26 := by
    unfold tripleNear
    decide +kernel
  have edge26 : tripleNear tripleBaseVertex26 tripleBaseVertex27 := by
    unfold tripleNear
    decide +kernel
  have edge27 : tripleNear tripleBaseVertex27 tripleBaseVertex28 := by
    unfold tripleNear
    decide +kernel
  have edge28 : tripleNear tripleBaseVertex28 tripleBaseVertex29 := by
    unfold tripleNear
    decide +kernel
  have edge29 : tripleNear tripleBaseVertex29 tripleBaseVertex30 := by
    unfold tripleNear
    decide +kernel
  have edge30 : tripleNear tripleBaseVertex30 tripleBaseVertex31 := by
    unfold tripleNear
    decide +kernel
  have edge31 : tripleNear tripleBaseVertex31 tripleBaseVertex32 := by
    unfold tripleNear
    decide +kernel
  exact ((((((((Relation.ReflTransGen.single (r := tripleNear) edge24).tail edge25).tail edge26).tail edge27).tail edge28).tail edge29).tail edge30).tail edge31)

private theorem tripleBaseSegment32 :
    Relation.ReflTransGen tripleNear tripleBaseVertex32 tripleBaseVertex38 := by
  have edge32 : tripleNear tripleBaseVertex32 tripleBaseVertex33 := by
    unfold tripleNear
    decide +kernel
  have edge33 : tripleNear tripleBaseVertex33 tripleBaseVertex34 := by
    unfold tripleNear
    decide +kernel
  have edge34 : tripleNear tripleBaseVertex34 tripleBaseVertex35 := by
    unfold tripleNear
    decide +kernel
  have edge35 : tripleNear tripleBaseVertex35 tripleBaseVertex36 := by
    unfold tripleNear
    decide +kernel
  have edge36 : tripleNear tripleBaseVertex36 tripleBaseVertex37 := by
    unfold tripleNear
    decide +kernel
  have edge37 : tripleNear tripleBaseVertex37 tripleBaseVertex38 := by
    unfold tripleNear
    decide +kernel
  exact ((((((Relation.ReflTransGen.single (r := tripleNear) edge32).tail edge33).tail edge34).tail edge35).tail edge36).tail edge37)

private theorem tripleBasePath :
    Relation.ReflTransGen tripleNear tripleBaseVertex0 tripleBaseVertex38 :=
  (((tripleBaseSegment0.trans tripleBaseSegment8).trans tripleBaseSegment16).trans
    tripleBaseSegment24).trans tripleBaseSegment32

private theorem tripleCoreA_card (d : ℕ) (hd : 2 ≤ d) :
    (tripleCoreA d).card = d := by
  rw [tripleCoreA, Finset.card_insert_of_notMem (by simp), Nat.card_Icc]
  omega

private theorem triple_disjoint_interval {a b c d : ℕ} (h : b < c) :
    Disjoint (Finset.Icc a b) (Finset.Icc c d) := by
  rw [Finset.disjoint_left]
  intro n h₁ h₂
  simp only [Finset.mem_Icc] at h₁ h₂
  omega

private theorem tripleCoreA_insert_double_expand (d x : ℕ) (hd : 3 ≤ d) :
    insert x (tripleCoreA d) + insert x (tripleCoreA d) =
      (((tripleCoreA (2*d) ∪ {x}) ∪ Finset.Icc (x+2) (x+d)) ∪ {x+x}) := by
  rw [double_insert_union, tripleCoreA_double d hd]
  ext n
  simp only [tripleCoreA, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    singleton_add_mem_nat, Finset.mem_Icc]
  constructor
  · rintro (((h | h) | ⟨y, h | h, e⟩) | h)
    · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
    · exact Or.inl (Or.inl (Or.inr (by omega)))
    · exact Or.inl (Or.inr (by omega))
    · exact Or.inr h
  · rintro ((((h | h) | h) | h) | h)
    · exact Or.inl (Or.inl (Or.inl h))
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inl (Or.inr ⟨0, Or.inl rfl, by omega⟩)
    · exact Or.inl (Or.inr ⟨n-x, Or.inr (by omega), by omega⟩)
    · exact Or.inr h

private theorem tripleCoreA_insert_triple_expand (d x : ℕ) (hd : 3 ≤ d) :
    (insert x (tripleCoreA d) + insert x (tripleCoreA d)) + insert x (tripleCoreA d) =
      (((((tripleCoreA (3*d) ∪ {x}) ∪ Finset.Icc (x+2) (x+2*d)) ∪ {x+x}) ∪
        Finset.Icc (x+x+2) (x+x+d)) ∪ {x+x+x}) := by
  rw [triple_insert_union, tripleCoreA_triple d hd, tripleCoreA_double d hd]
  ext n
  simp only [tripleCoreA, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    singleton_add_mem_nat, Finset.mem_Icc]
  constructor
  · rintro (((h | h) | ⟨y, h | h, e⟩) | ⟨y, h | h, e⟩ | h) <;> omega
  · rintro ((((((h | h) | h) | h) | h) | h) | h)
    · exact Or.inl (Or.inl (Or.inl h))
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inl (Or.inr ⟨0, Or.inl rfl, by omega⟩)
    · exact Or.inl (Or.inr ⟨n-x, Or.inr (by omega), by omega⟩)
    · exact Or.inr (Or.inl ⟨0, Or.inl rfl, by omega⟩)
    · exact Or.inr (Or.inl ⟨n-(x+x), Or.inr (by omega), by omega⟩)
    · exact Or.inr (Or.inr h)

private theorem tripleCoreA_insert_card (d x : ℕ) (hd : 3 ≤ d) (hx : d < x) :
    (insert x (tripleCoreA d)).card = d+1 := by
  rw [Finset.card_insert_of_notMem, tripleCoreA_card d (by omega)]
  simp only [tripleCoreA, Finset.mem_insert, Finset.mem_Icc]
  omega

private theorem tripleCoreA_small (d x : ℕ) (hd : 5 ≤ d) (hx : d+1 ≤ x)
    (hx' : x ≤ 2*d-1) :
    tripleSizes (insert x (tripleCoreA d)) = (x+d+1, 2*x+d+1) := by
  have hDouble : (insert x (tripleCoreA d) + insert x (tripleCoreA d)) =
      insert (x+x) (tripleCoreA (x+d)) := by
    rw [tripleCoreA_insert_double_expand d x (by omega)]
    ext n
    simp only [tripleCoreA, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc]
    omega
  have hTriple : (insert x (tripleCoreA d) + insert x (tripleCoreA d)) + insert x (tripleCoreA d) =
      insert (x+x+x) (tripleCoreA (x+x+d)) := by
    rw [tripleCoreA_insert_triple_expand d x (by omega)]
    ext n
    simp only [tripleCoreA, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc]
    omega
  unfold tripleSizes
  rw [hTriple, hDouble,
    tripleCoreA_insert_card (x+d) (x+x) (by omega) (by omega),
    tripleCoreA_insert_card (x+x+d) (x+x+x) (by omega) (by omega)]
  exact Prod.ext (by omega) (by omega)

private theorem tripleCoreA_middle_double (d x : ℕ) (hd : 5 ≤ d)
    (hx : 2*d ≤ x) (hx' : x ≤ 3*d-1) :
    (insert x (tripleCoreA d) + insert x (tripleCoreA d)).card =
      3*d+(if x = 2*d then 0 else 1) := by
  rw [tripleCoreA_insert_double_expand d x (by omega), Finset.union_singleton,
    Finset.union_singleton]
  have hDis : Disjoint (insert x (tripleCoreA (2*d))) (Finset.Icc (x+2) (x+d)) := by
    rw [Finset.disjoint_left]
    intro n h₁ h₂
    simp only [tripleCoreA, Finset.mem_insert, Finset.mem_Icc] at h₁ h₂
    omega
  have hTop : x+x ∉ insert x (tripleCoreA (2*d)) ∪ Finset.Icc (x+2) (x+d) := by
    simp only [tripleCoreA, Finset.mem_union, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [Finset.card_insert_of_notMem hTop, Finset.card_union_of_disjoint hDis, Nat.card_Icc]
  by_cases h : x = 2*d
  · rw [if_pos h, Finset.insert_eq_of_mem, tripleCoreA_card]
    · omega
    · omega
    · simp only [tripleCoreA, Finset.mem_insert, Finset.mem_Icc]
      omega
  · rw [if_neg h, Finset.card_insert_of_notMem, tripleCoreA_card]
    · omega
    · omega
    · simp only [tripleCoreA, Finset.mem_insert, Finset.mem_Icc]
      omega

private theorem tripleCoreA_middle_triple (d x : ℕ) (hd : 5 ≤ d)
    (hx : 2*d ≤ x) (hx' : x ≤ 3*d-1) :
    ((insert x (tripleCoreA d) + insert x (tripleCoreA d)) + insert x (tripleCoreA d)).card =
      x+3*d+(if x = 2*d then 0 else 1) := by
  have hSet : (insert x (tripleCoreA d) + insert x (tripleCoreA d)) + insert x (tripleCoreA d) =
      insert (x+x+x) (insert (x+x) (tripleCoreA (x+2*d)) ∪ Finset.Icc (x+x+2) (x+x+d)) := by
    rw [tripleCoreA_insert_triple_expand d x (by omega)]
    ext n
    simp only [tripleCoreA, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc]
    omega
  have hDis : Disjoint (insert (x+x) (tripleCoreA (x+2*d))) (Finset.Icc (x+x+2) (x+x+d)) := by
    rw [Finset.disjoint_left]
    intro n h₁ h₂
    simp only [tripleCoreA, Finset.mem_insert, Finset.mem_Icc] at h₁ h₂
    omega
  have hTop : x+x+x ∉ insert (x+x) (tripleCoreA (x+2*d)) ∪ Finset.Icc (x+x+2) (x+x+d) := by
    simp only [tripleCoreA, Finset.mem_union, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hSet, Finset.card_insert_of_notMem hTop, Finset.card_union_of_disjoint hDis, Nat.card_Icc]
  by_cases h : x = 2*d
  · rw [if_pos h, Finset.insert_eq_of_mem, tripleCoreA_card]
    · omega
    · omega
    · simp only [tripleCoreA, Finset.mem_insert, Finset.mem_Icc]
      omega
  · rw [if_neg h, Finset.card_insert_of_notMem, tripleCoreA_card]
    · omega
    · omega
    · simp only [tripleCoreA, Finset.mem_insert, Finset.mem_Icc]
      omega

private theorem tripleCoreA_last (d : ℕ) (hd : 5 ≤ d) :
    tripleSizes (insert (3*d+1) (tripleCoreA d)) = (3*d+1, 6*d+1) := by
  have h₀ : 0 ∈ tripleCoreA d := by simp [tripleCoreA]
  have h₁ : d ∈ tripleCoreA d := by
    simp only [tripleCoreA, Finset.mem_insert, Finset.mem_Icc]
    omega
  have hBound : ∀ a ∈ tripleCoreA d, a ≤ d := by
    intro a ha
    simp only [tripleCoreA, Finset.mem_insert, Finset.mem_Icc] at ha
    omega
  obtain ⟨_, hDouble, hTriple⟩ :=
    far_insert_cards (by omega : 0 < d) hBound h₀ h₁ (Nat.le_succ (3*d))
  rw [tripleCoreA_double d (by omega), tripleCoreA_card, tripleCoreA_card] at hDouble
  · have hOld : ((tripleCoreA d+tripleCoreA d)+tripleCoreA d).card = 3*d := by
      rw [tripleCoreA_triple d (by omega), tripleCoreA_card]
      omega
    rw [hOld, tripleCoreA_double d (by omega), tripleCoreA_card, tripleCoreA_card,
      if_neg (by omega : 3*d+1 ≠ 3*d)] at hTriple
    · apply Prod.ext
      · change (insert (3*d+1) (tripleCoreA d) + insert (3*d+1) (tripleCoreA d)).card = 3*d+1
        change (insert (3*d+1) (tripleCoreA d) + insert (3*d+1) (tripleCoreA d)).card = _ at hDouble
        omega
      · change ((insert (3*d+1) (tripleCoreA d) + insert (3*d+1) (tripleCoreA d)) +
          insert (3*d+1) (tripleCoreA d)).card = 6*d+1
        change ((insert (3*d+1) (tripleCoreA d) + insert (3*d+1) (tripleCoreA d)) +
          insert (3*d+1) (tripleCoreA d)).card = _ at hTriple
        omega
    all_goals omega
  all_goals omega

private def tripleCoreB (d : ℕ) : Finset ℕ := Finset.Icc 0 1 ∪ Finset.Icc 3 d

private theorem tripleCoreB_double (d : ℕ) (hd : 5 ≤ d) :
    tripleCoreB d+tripleCoreB d = Finset.Icc 0 (2*d) := by
  simp only [tripleCoreB, Finset.union_add, Finset.add_union,
    nat_interval_sum 0 1 0 1 (by omega) (by omega),
    nat_interval_sum 0 1 3 d (by omega) (by omega),
    nat_interval_sum 3 d 0 1 (by omega) (by omega),
    nat_interval_sum 3 d 3 d (by omega) (by omega)]
  ext n
  simp only [Finset.mem_union, Finset.mem_Icc]
  omega

private theorem tripleCoreB_triple (d : ℕ) (hd : 5 ≤ d) :
    (tripleCoreB d+tripleCoreB d)+tripleCoreB d = Finset.Icc 0 (3*d) := by
  rw [tripleCoreB_double d hd]
  simp only [tripleCoreB, Finset.add_union,
    nat_interval_sum 0 (2*d) 0 1 (by omega) (by omega),
    nat_interval_sum 0 (2*d) 3 d (by omega) (by omega)]
  ext n
  simp only [Finset.mem_union, Finset.mem_Icc]
  omega

private theorem tripleCoreB_insert_card (d x : ℕ) (hd : 5 ≤ d) (hx : d < x) :
    (insert x (tripleCoreB d)).card = d+1 := by
  have hDis : Disjoint (Finset.Icc 0 1) (Finset.Icc 3 d) :=
    triple_disjoint_interval (by omega)
  have hn : x ∉ tripleCoreB d := by
    simp only [tripleCoreB, Finset.mem_union, Finset.mem_Icc]
    omega
  rw [Finset.card_insert_of_notMem hn, tripleCoreB, Finset.card_union_of_disjoint hDis]
  simp only [Nat.card_Icc]
  omega

private theorem tripleCoreB_shift (d x : ℕ) (hd : 5 ≤ d) :
    ({x}:Finset ℕ)+tripleCoreB d = Finset.Icc x (x+1) ∪ Finset.Icc (x+3) (x+d) := by
  simp only [tripleCoreB, Finset.add_union, singleton_add_interval x 0 1 (by omega),
    singleton_add_interval x 3 d (by omega), Nat.add_zero]

private theorem tripleCoreB_small (d x : ℕ) (hd : 5 ≤ d) (hx : d+1 ≤ x)
    (hx' : x ≤ 2*d-2) :
    tripleSizes (insert x (tripleCoreB d)) = (x+d+2, 2*x+d+2) := by
  have hDouble : (insert x (tripleCoreB d) + insert x (tripleCoreB d)) =
      insert (x+x) (Finset.Icc 0 (x+d)) := by
    rw [double_insert_union, tripleCoreB_double d hd, tripleCoreB_shift d x hd]
    ext n
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc]
    omega
  have hTriple : (insert x (tripleCoreB d) + insert x (tripleCoreB d)) + insert x (tripleCoreB d) =
      insert (x+x+x) (Finset.Icc 0 (x+x+d)) := by
    rw [triple_insert_union, tripleCoreB_triple d hd, tripleCoreB_double d hd,
      tripleCoreB_shift d (x+x) hd, singleton_add_interval x 0 (2*d) (by omega)]
    ext n
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc]
    omega
  unfold tripleSizes
  rw [hTriple, hDouble, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem]
  · simp only [Nat.card_Icc]
    exact Prod.ext (by omega) (by omega)
  all_goals
    simp only [Finset.mem_Icc]
    omega

private theorem tripleCoreB_special (d : ℕ) (hd : 5 ≤ d) :
    tripleSizes (insert (2*d) (tripleCoreB d)) = (3*d+1, 5*d+1) := by
  have hDouble : (insert (2*d) (tripleCoreB d) + insert (2*d) (tripleCoreB d)) =
      insert (4*d) (Finset.Icc 0 (2*d+1) ∪ Finset.Icc (2*d+3) (3*d)) := by
    rw [double_insert_union, tripleCoreB_double d hd, tripleCoreB_shift d (2*d) hd]
    ext n
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc]
    omega
  have hTriple : (insert (2*d) (tripleCoreB d) + insert (2*d) (tripleCoreB d)) +
      insert (2*d) (tripleCoreB d) =
      insert (6*d) (Finset.Icc 0 (4*d+1) ∪ Finset.Icc (4*d+3) (5*d)) := by
    rw [triple_insert_union, tripleCoreB_triple d hd, tripleCoreB_double d hd,
      tripleCoreB_shift d (2*d+2*d) hd, singleton_add_interval (2*d) 0 (2*d) (by omega)]
    ext n
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc]
    omega
  have hdD : Disjoint (Finset.Icc 0 (2*d+1)) (Finset.Icc (2*d+3) (3*d)) :=
    triple_disjoint_interval (by omega)
  have hdT : Disjoint (Finset.Icc 0 (4*d+1)) (Finset.Icc (4*d+3) (5*d)) :=
    triple_disjoint_interval (by omega)
  unfold tripleSizes
  rw [hTriple, hDouble, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_union_of_disjoint hdD, Finset.card_union_of_disjoint hdT]
  · simp only [Nat.card_Icc]
    exact Prod.ext (by omega) (by omega)
  all_goals
    simp only [Finset.mem_union, Finset.mem_Icc]
    omega

private def tripleNamed {k : ℕ} (u : ℕ × ℕ) (A : Finset ℕ)
    (hCard : A.card = k) (hSizes : tripleSizes A = u) : tripleVertex k :=
  ⟨u, ⟨A, hCard, hSizes⟩⟩

private def tripleSmallA {d x : ℕ} (hd : 5 ≤ d) (hx : d+1 ≤ x) (hx' : x ≤ 2*d-1) :
    tripleVertex (d+1) :=
  tripleNamed (x+d+1, 2*x+d+1) (insert x (tripleCoreA d))
    (tripleCoreA_insert_card d x (by omega) (by omega)) (tripleCoreA_small d x hd hx hx')

private def tripleSmallB {d x : ℕ} (hd : 5 ≤ d) (hx : d+1 ≤ x) (hx' : x ≤ 2*d-2) :
    tripleVertex (d+1) :=
  tripleNamed (x+d+2, 2*x+d+2) (insert x (tripleCoreB d))
    (tripleCoreB_insert_card d x hd (by omega)) (tripleCoreB_small d x hd hx hx')

private def tripleMiddleA {d x : ℕ} (hd : 5 ≤ d) (hx : 2*d ≤ x) (hx' : x ≤ 3*d-1) :
    tripleVertex (d+1) :=
  tripleNamed (3*d+(if x = 2*d then 0 else 1), x+3*d+(if x = 2*d then 0 else 1))
    (insert x (tripleCoreA d)) (tripleCoreA_insert_card d x (by omega) (by omega))
    (Prod.ext (tripleCoreA_middle_double d x hd hx hx') (tripleCoreA_middle_triple d x hd hx hx'))

private def tripleSpecialB {d : ℕ} (hd : 5 ≤ d) : tripleVertex (d+1) :=
  tripleNamed (3*d+1, 5*d+1) (insert (2*d) (tripleCoreB d))
    (tripleCoreB_insert_card d (2*d) hd (by omega)) (tripleCoreB_special d hd)

private def tripleLastA {d : ℕ} (hd : 5 ≤ d) : tripleVertex (d+1) :=
  tripleNamed (3*d+1, 6*d+1) (insert (3*d+1) (tripleCoreA d))
    (tripleCoreA_insert_card d (3*d+1) (by omega) (by omega)) (tripleCoreA_last d hd)

private theorem tripleSmallPath {d x : ℕ} (hd : 5 ≤ d) (hx : d+1 ≤ x)
    (hx' : x ≤ 2*d-1) :
    Relation.ReflTransGen tripleNear
      (tripleSmallA hd (le_refl (d+1)) (by omega)) (tripleSmallA hd hx hx') := by
  induction x, hx using Nat.le_induction with
  | base => exact .refl
  | succ x hx ih =>
    have ha : x ≤ 2*d-1 := by omega
    have hb : x ≤ 2*d-2 := by omega
    have hc : d+1 ≤ x+1 := by omega
    have h₁ : tripleNear (tripleSmallA hd hx ha) (tripleSmallB hd hx hb) := by
      simp only [tripleNear, tripleSmallA, tripleSmallB, tripleNamed]
      omega
    have h₂ : tripleNear (tripleSmallB hd hx hb) (tripleSmallA hd hc hx') := by
      simp only [tripleNear, tripleSmallB, tripleSmallA, tripleNamed]
      omega
    exact ((ih ha).tail h₁).tail h₂

private theorem tripleMiddlePath {d x : ℕ} (hd : 5 ≤ d) (hx : 2*d+1 ≤ x)
    (hx' : x ≤ 3*d-1) :
    Relation.ReflTransGen tripleNear
      (tripleMiddleA hd (by omega : 2*d ≤ 2*d+1) (by omega))
      (tripleMiddleA hd (by omega : 2*d ≤ x) hx') := by
  induction x, hx using Nat.le_induction with
  | base => exact .refl
  | succ x hx ih =>
    have ha : x ≤ 3*d-1 := by omega
    have hb : 2*d ≤ x := by omega
    have hEdge : tripleNear (tripleMiddleA hd hb ha)
        (tripleMiddleA hd (by omega : 2*d ≤ x+1) hx') := by
      simp only [tripleNear, tripleMiddleA, tripleNamed, if_neg (by omega : x ≠ 2*d),
        if_neg (by omega : x+1 ≠ 2*d)]
      omega
    exact (ih ha).tail hEdge

private theorem tripleStartPath {d : ℕ} (hd : 5 ≤ d) :
    ∃ u v : tripleVertex (d+1), u.val = (2*(d+1),3*(d+1)) ∧
      v.val = (3*(d+1)-2,6*(d+1)-5) ∧ Relation.ReflTransGen tripleNear u v := by
  let first := tripleSmallA hd (le_refl (d+1)) (by omega)
  let smallEnd := tripleSmallA hd (x := 2*d-1) (by omega) le_rfl
  let middleZero := tripleMiddleA hd (le_refl (2*d)) (by omega)
  let middleStart := tripleMiddleA hd (x := 2*d+1) (by omega) (by omega)
  let middleEnd := tripleMiddleA hd (x := 3*d-1) (by omega) le_rfl
  let last := tripleLastA hd
  have h₁ : tripleNear smallEnd middleZero := by
    simp only [smallEnd, middleZero, tripleNear, tripleSmallA, tripleMiddleA, tripleNamed,
      if_true, if_pos rfl]
    omega
  have h₂ : tripleNear middleZero (tripleSpecialB hd) := by
    simp only [middleZero, tripleNear, tripleMiddleA, tripleSpecialB, tripleNamed,
      if_true]
    omega
  have hNext : tripleNear (tripleSpecialB hd) middleStart := by
    simp only [middleStart, tripleNear, tripleSpecialB, tripleMiddleA, tripleNamed,
      if_neg (by omega : 2*d+1 ≠ 2*d)]
    omega
  have h₃ : tripleNear middleEnd last := by
    simp only [middleEnd, last, tripleNear, tripleMiddleA, tripleLastA, tripleNamed,
      if_neg (by omega : 3*d-1 ≠ 2*d)]
    omega
  have hSmall : Relation.ReflTransGen tripleNear first smallEnd := tripleSmallPath hd _ _
  have hMid : Relation.ReflTransGen tripleNear middleStart middleEnd :=
    tripleMiddlePath hd (le_refl (2*d+1) |>.trans (by omega : 2*d+1 ≤ 3*d-1)) le_rfl
  refine ⟨first, last, ?_, ?_, ?_⟩
  · exact Prod.ext (by dsimp [first, tripleSmallA, tripleNamed]; omega)
      (by dsimp [first, tripleSmallA, tripleNamed]; omega)
  · exact Prod.ext (by dsimp [last, tripleLastA, tripleNamed]; omega)
      (by dsimp [last, tripleLastA, tripleNamed]; omega)
  · exact ((((hSmall.tail h₁).tail h₂).tail hNext).trans hMid).tail h₃

private theorem tripleFullPath (k : ℕ) (hk : 6 ≤ k) :
    ∃ u v : tripleVertex k, u.val = (2*k,3*k) ∧
      v.val = ((k+1).choose 2,(k+2).choose 3) ∧ Relation.ReflTransGen tripleNear u v := by
  induction k, hk using Nat.le_induction with
  | base =>
    exact ⟨tripleBaseVertex0, tripleBaseVertex38, rfl, rfl, tripleBasePath⟩
  | succ k hk ih =>
    obtain ⟨u, v, hu, hv, hOld⟩ := ih
    obtain ⟨s, t, hs, ht, hStart⟩ := tripleStartPath (d := k) (by omega)
    have hSmall : 2 ≤ k := by omega
    have hLift : Relation.ReflTransGen tripleNear (tripleLift hSmall false u)
        (tripleLift hSmall false v) := by
      clear hv
      induction hOld with
      | refl => exact .refl
      | tail _ hEdge ih => exact ih.trans (triple_lift_edge hSmall hEdge)
    have ht' : t = tripleLift hSmall false u := by
      apply Subtype.ext
      simp only [ht, tripleLift, tripleLiftPoint, hu, Bool.false_eq_true, if_false, Nat.sub_zero]
      exact Prod.ext (by omega) (by omega)
    refine ⟨s, tripleLift hSmall false v, hs, ?_, hStart.trans (ht'.symm ▸ hLift)⟩
    simp only [tripleLift, tripleLiftPoint, hv, Bool.false_eq_true, if_false, Nat.sub_zero]
    have hChooseTwo : (k+1+1).choose 2 = (k+1).choose 2+(k+1) := by
      rw [Nat.choose_succ_succ']
      simp [Nat.add_comm]
    have hChooseThree : (k+1+2).choose 3 = (k+2).choose 2+(k+2).choose 3 := by
      rw [show k+1+2 = (k+2)+1 by omega, Nat.choose_succ_succ']
    exact Prod.ext (by rw [hChooseTwo]; omega) (by rw [hChooseThree, hChooseTwo]; omega)

theorem wishpool_solution : wishpool_target_prop := by
  intro G _ _ _ k t hk
  constructor
  · rintro ⟨A,hA,hSize⟩
    have hNonempty : A.Nonempty := Finset.card_pos.mp (by omega)
    have hNontrivial : Nontrivial G := by
      by_contra hn
      letI : Subsingleton G := not_nontrivial_iff_subsingleton.mp hn
      have hc := Finset.card_le_one_of_subsingleton A
      omega
    have hLower := triple_card_lower hNonempty
    have hUpper := triple_card_upper A
    have hExcluded := triple_card_excludes_successor A (by omega : 2 ≤ A.card)
    rw [hSize, hA] at hLower hUpper hExcluded
    refine ⟨hNontrivial, ?_⟩
    by_cases h : t = 3*k-2
    · exact Or.inl h
    · right
      omega
  · rintro ⟨hNontrivial,h | ⟨hLower,hUpper⟩⟩
    · letI := hNontrivial
      obtain ⟨A,hCard,hSize⟩ := triple_minimum_constructed k (by omega)
      obtain ⟨B,hB,hBSize⟩ := triple_transfer (G := G) A
      exact ⟨B,hB.trans hCard,hBSize.trans (hSize.trans h.symm)⟩
    · letI := hNontrivial
      obtain ⟨u,v,hu,hv,hPath⟩ := tripleFullPath k hk
      obtain ⟨A,hCard,hSize⟩ := triple_path_intermediate (z := t) hPath
        (by simpa only [hu] using hLower) (by simpa only [hv] using hUpper)
      obtain ⟨B,hB,hBSize⟩ := triple_transfer (G := G) A
      exact ⟨B,hB.trans hCard,hBSize.trans hSize⟩
