module

public import KatzTao.Record.CopyRules

/-! The three copies of DFZ §VIII, 109 as an operator on inequalities.
Copy (A,D) over (B,C) to (R,S), then B over (A,C,R) to U,
then U over (A,B,R). Insert the input inequality on (A,BU,CR,D). -/

@[expose] public section

noncomputable section
namespace C3b.Cuts
set_option maxHeartbeats 75000000
set_option maxRecDepth 8000
universe u

variable {Ω α β γ δ : Type u}

private theorem account (k p q r : ℝ) (hk : 0 ≤ k) (hp : 0 ≤ p) (hq : k + r ≤ q) (hr : 0 ≤ r)
    (h1 h2 h3 h4 h5 h6 h7 h9 h10 h11 h12 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h28 h30 h31 h33 h34
        h35 h36 h37 h38 h39 h46 h47 h48 h49 h50 h51 h52 h54 h55 h62 h63 h64 h65 h66 h67 h68 h69 h71
        h74 h75 h79 h80 h81 h83 h84 h85 h86 h87 h95 h96 h98 h100 h102 h112 h114 h118 h119 h126 h127
        h128 h129 h130 h132 h133 h134 h136 h137 h138 h139 h140 h141 h142 h143 h144 h145 h147 h148
        h149 h150 h151 h157 h158 h159 h160 h162 h164 h165 h176 h178 h180 h181 h182 h183 h190 h191
        h215 h247 h254 h255 : ℝ)
    (r0 : h54 + h15 - h6 - h63 = 0)
    (r3 : h50 - h11 = 0)
    (r4 : h48 - h9 = 0)
    (r6 : h36 - h12 = 0)
    (r7 : h34 - h10 = 0)
    (r9 : h22 - h7 = 0)
    (r10 : h20 - h5 = 0)
    (r11 : h18 - h3 = 0)
    (r12 : h16 - h1 = 0)
    (r13 : h85 + h63 - h21 - h127 = 0)
    (r14 : h85 - h23 = 0)
    (r15 : h84 - h22 = 0)
    (r16 : h81 - h19 = 0)
    (r17 : h80 - h18 = 0)
    (r18 : h69 - h7 = 0)
    (r19 : h68 - h6 = 0)
    (r20 : h65 - h3 = 0)
    (r21 : h64 - h2 = 0)
    (r22 : h147 + h127 - h19 - h255 = 0)
    (r23 : h147 - h83 = 0)
    (r25 : h145 - h81 = 0)
    (r26 : h144 - h80 = 0)
    (r28 : h130 - h66 = 0)
    (r29 : h129 - h65 = 0)
    (r30 : h128 - h64 = 0)
    (r57 : 0 ≤ h181 + h182 - h180 - h183)
    (r65 : 0 ≤ h149 + h150 - h148 - h151)
    (r68 : 0 ≤ h137 + h138 - h136 - h139)
    (r93 : 0 ≤ h37 + h38 - h36 - h39)
    (r153 : 0 ≤ h51 + h54 - h50 - h55)
    (r252 : 0 ≤ h165 + h180 - h164 - h181)
    (r262 : 0 ≤ h129 + h144 - h128 - h145)
    (r279 : 0 ≤ h47 + h62 - h46 - h63)
    (r283 : 0 ≤ h39 + h54 - h38 - h55)
    (r292 : 0 ≤ h5 + h20 - h4 - h21)
    (r324 : 0 ≤ h133 + h164 - h132 - h165)
    (r331 : 0 ≤ h87 + h118 - h86 - h119)
    (r347 : 0 ≤ h23 + h54 - h22 - h55)
    (r350 : 0 ≤ h17 + h48 - h16 - h49)
    (r351 : 0 ≤ h15 + h46 - h14 - h47)
    (r357 : 0 ≤ h3 + h34 - h2 - h35)
    (r423 : 0 ≤ h127 + h254 - h126 - h255)
    (r638 : 0 ≤ h162 + h176 - h160 - h178)
    (r639 : 0 ≤ h143 + h157 - h141 - h159)
    (r644 : 0 ≤ h134 + h148 - h132 - h150)
    (r654 : 0 ≤ h98 + h112 - h96 - h114)
    (r669 : 0 ≤ h35 + h49 - h33 - h51)
    (r672 : 0 ≤ h14 + h28 - h12 - h30)
    (r788 : 0 ≤ h38 + h100 - h36 - h102)
    (r796 : 0 ≤ h22 + h84 - h20 - h86)
    (r803 : 0 ≤ h7 + h69 - h5 - h71)
    (r844 : 0 ≤ h54 + h180 - h52 - h182)
    (r864 : 0 ≤ h14 + h140 - h12 - h142)
    (r902 : 0 ≤ h132 + h136 - h128 - h140)
    (r979 : 0 ≤ h71 + h83 - h67 - h87)
    (r1030 : 0 ≤ h132 + h160 - h128 - h164)
    (r1046 : 0 ≤ h68 + h96 - h64 - h100)
    (r1061 : 0 ≤ h5 + h33 - h1 - h37)
    (r1100 : 0 ≤ h54 + h114 - h50 - h118)
    (r1119 : 0 ≤ h15 + h75 - h11 - h79)
    (r1164 : 0 ≤ h54 + h178 - h50 - h182)
    (r1181 : 0 ≤ h21 + h145 - h17 - h149)
    (r1183 : 0 ≤ h15 + h139 - h11 - h143)
    (r1216 : 0 ≤ h142 + h150 - h134 - h158)
    (r1217 : 0 ≤ h141 + h149 - h133 - h157)
    (r1231 : 0 ≤ h79 + h87 - h71 - h95)
    (r1239 : 0 ≤ h47 + h55 - h39 - h63)
    (r1247 : 0 ≤ h15 + h23 - h7 - h31)
    (r1271 : 0 ≤ h159 + h183 - h151 - h191)
    (r1272 : 0 ≤ h158 + h182 - h150 - h190)
    (r1287 : 0 ≤ h95 + h119 - h87 - h127)
    (r1304 : 0 ≤ h30 + h54 - h22 - h62)
    (r1311 : 0 ≤ h15 + h39 - h7 - h47)
    (r1367 : 0 ≤ h31 + h87 - h23 - h95)
    (r1380 : 0 ≤ h10 + h66 - h2 - h74)
    (r1383 : 0 ≤ h127 + h247 - h119 - h255)
    (r1444 : 0 ≤ h10 + h130 - h2 - h138)
    (r1445 : 0 ≤ h9 + h129 - h1 - h137)
    (r1552 : 0 ≤ h54 + h102 - h38 - h118)
    (r1618 : 0 ≤ h52 + h164 - h36 - h180)
    (r1680 : 0 ≤ h54 + h86 - h22 - h118)
    (r1686 : 0 ≤ h48 + h80 - h16 - h112)
    (r1700 : 0 ≤ h34 + h66 - h2 - h98)
    (r1711 : 0 ≤ h119 + h215 - h87 - h247)
    (r1750 : 0 ≤ h48 + h144 - h16 - h176)
    (r1764 : 0 ≤ h34 + h130 - h2 - h162)
    (r1767 : 0 ≤ h127 + h191 - h63 - h255)
    (r1768 : 0 ≤ h126 + h190 - h62 - h254)
    (r1807 : 0 ≤ h87 + h151 - h23 - h215)
    (input : 0 ≤ form k p q r h1 h66 h20 h67 h21 h86 h87 h9 h74 h75 h28) :
    0 ≤ 2 * form (3 * k + 3 * q + r) (7 * k + 4 * p + 5 * q + 7 * r) (3 * k + 5 * q + 3 * r)
        (k + q + 3 * r)
      h1 h2 h4 h3 h5 h6 h7 h9 h10 h11 h12 := by
  unfold form at input ⊢
  have hq0 : 0 ≤ q := (add_nonneg hk hr).trans hq
  have hd : 0 ≤ 2 * q - 2 * k - 2 * r := by linarith only [hq]
  linear_combination
    (28 * k + 8 * p + 24 * q + 24 * r) * (r0)
    - (k + 5 * q + r) * (r3 + r6 + r12)
    + (k + 5 * q + r) * (r4 + r7)
    - (10 * k + 14 * q + 14 * r) * (r9)
    + (6 * k + 10 * q + 10 * r) * (r10)
    + (5 * k + 9 * q + 5 * r) * (r11 + r17)
    + (8 * k + 4 * p + 8 * q + 8 * r) * (r13 + r331 + r1287)
    - (8 * k + 4 * p + 8 * q + 8 * r) * (r14)
    + (8 * k + 4 * p + 4 * r) * (r15 + r796)
    - (4 * k + 4 * q + 4 * r) * (r16 + r23 + r25)
    + (4 * q + 4 * r) * (r18 + r803)
    + (2 * q - 2 * k - 2 * r) * (r19 + r654 + r788 + r1046 + r1100 + r1552 + r1686 + r1700)
    + (7 * k + 7 * q + 7 * r) * (r20 + r26 + r29)
    - (6 * k + 10 * q + 6 * r) * (r21)
    + (4 * k + 4 * q + 4 * r) * (r22 + r979)
    + (2 * k + 2 * q + 2 * r) * (r28 + r93 + r153 + r283 + r350 + r357 + r669 + r1061 + r1181 +
        r1383 + r1711 + r1807)
    - (8 * k + 8 * q + 8 * r) * (r30)
    + (k + q + r) * (r57 + r65 + r68 + r252 + r324 + r423 + r638 + r639 + r644 + r844 + r864 + r902
        + r1030 + r1164 + r1183 + r1216 + r1217 + r1271 + r1272 + r1444 + r1445 + r1618 + r1750 +
        r1764 + r1767 + r1768)
    + (6 * k + 6 * q + 6 * r) * (r262)
    + (5 * k + q + r) * (r279 + r351)
    + (14 * k + 8 * p + 10 * q + 14 * r) * (r292)
    + (10 * k + 4 * p + 10 * q + 10 * r) * (r347)
    + (4 * k) * (r672 + r1119 + r1231 + r1304 + r1380)
    + (14 * k + 4 * p + 14 * q + 14 * r) * (r1239 + r1311)
    + (4 * k + 4 * p + 8 * q + 8 * r) * (r1247 + r1367)
    + (12 * k + 4 * p + 4 * q + 12 * r) * (r1680)
    + 4 * input

/-- The exchange does not require a fixed ratio k/r. In particular the
output ratio can be strictly between consecutive integers. -/
theorem exchange {k p q r : ℝ} (h : Valid.{u} k p q r)
    (hk : 0 ≤ k) (hp : 0 ≤ p) (hq : k + r ≤ q) (hr : 0 ≤ r) :
    Valid.{u} (3 * k + 3 * q + r) (7 * k + 4 * p + 5 * q + 7 * r) (3 * k + 5 * q + 3 * r)
        (k + q + 3 * r) := by
  intro Ω α β γ δ P0 A B C D
  obtain ⟨P1, c1⟩ := exists_cond_copy P0 (fun x => (B x, C x))
  obtain ⟨P2, c2⟩ := exists_cond_copy P1 (fun x => (A x.1, C x.1, A x.2))
  obtain ⟨P3, c3⟩ := exists_cond_copy P2 (fun x => (A x.1.1, B x.1.1, A x.1.2))
  let h1 := ent P0 (fun x => (A x))
  let h2 := ent P0 (fun x => (B x))
  let h3 := ent P0 (fun x => (A x, B x))
  let h4 := ent P0 (fun x => (C x))
  let h5 := ent P0 (fun x => (A x, C x))
  let h6 := ent P0 (fun x => (B x, C x))
  let h7 := ent P0 (fun x => (A x, B x, C x))
  let h9 := ent P0 (fun x => (A x, D x))
  let h10 := ent P0 (fun x => (B x, D x))
  let h11 := ent P0 (fun x => (A x, B x, D x))
  let h12 := ent P0 (fun x => (C x, D x))
  let h14 := ent P0 (fun x => (B x, C x, D x))
  let h15 := ent P0 (fun x => (A x, B x, C x, D x))
  let h16 := ent P1 (fun x => (A x.2))
  let h17 := ent P1 (fun x => (A x.1, A x.2))
  let h18 := ent P1 (fun x => (B x.1, A x.2))
  let h19 := ent P1 (fun x => (A x.1, B x.1, A x.2))
  let h20 := ent P1 (fun x => (C x.1, A x.2))
  let h21 := ent P1 (fun x => (A x.1, C x.1, A x.2))
  let h22 := ent P1 (fun x => (B x.1, C x.1, A x.2))
  let h23 := ent P1 (fun x => (A x.1, B x.1, C x.1, A x.2))
  let h28 := ent P1 (fun x => (C x.1, D x.1, A x.2))
  let h30 := ent P1 (fun x => (B x.1, C x.1, D x.1, A x.2))
  let h31 := ent P1 (fun x => (A x.1, B x.1, C x.1, D x.1, A x.2))
  let h33 := ent P1 (fun x => (A x.1, D x.2))
  let h34 := ent P1 (fun x => (B x.1, D x.2))
  let h35 := ent P1 (fun x => (A x.1, B x.1, D x.2))
  let h36 := ent P1 (fun x => (C x.1, D x.2))
  let h37 := ent P1 (fun x => (A x.1, C x.1, D x.2))
  let h38 := ent P1 (fun x => (B x.1, C x.1, D x.2))
  let h39 := ent P1 (fun x => (A x.1, B x.1, C x.1, D x.2))
  let h46 := ent P1 (fun x => (B x.1, C x.1, D x.1, D x.2))
  let h47 := ent P1 (fun x => (A x.1, B x.1, C x.1, D x.1, D x.2))
  let h48 := ent P1 (fun x => (A x.2, D x.2))
  let h49 := ent P1 (fun x => (A x.1, A x.2, D x.2))
  let h50 := ent P1 (fun x => (B x.1, A x.2, D x.2))
  let h51 := ent P1 (fun x => (A x.1, B x.1, A x.2, D x.2))
  let h52 := ent P1 (fun x => (C x.1, A x.2, D x.2))
  let h54 := ent P1 (fun x => (B x.1, C x.1, A x.2, D x.2))
  let h55 := ent P1 (fun x => (A x.1, B x.1, C x.1, A x.2, D x.2))
  let h62 := ent P1 (fun x => (B x.1, C x.1, D x.1, A x.2, D x.2))
  let h63 := ent P1 (fun x => (A x.1, B x.1, C x.1, D x.1, A x.2, D x.2))
  let h64 := ent P2 (fun x => (B x.2.1))
  let h65 := ent P2 (fun x => (A x.1.1, B x.2.1))
  let h66 := ent P2 (fun x => (B x.1.1, B x.2.1))
  let h67 := ent P2 (fun x => (A x.1.1, B x.1.1, B x.2.1))
  let h68 := ent P2 (fun x => (C x.1.1, B x.2.1))
  let h69 := ent P2 (fun x => (A x.1.1, C x.1.1, B x.2.1))
  let h71 := ent P2 (fun x => (A x.1.1, B x.1.1, C x.1.1, B x.2.1))
  let h74 := ent P2 (fun x => (B x.1.1, D x.1.1, B x.2.1))
  let h75 := ent P2 (fun x => (A x.1.1, B x.1.1, D x.1.1, B x.2.1))
  let h79 := ent P2 (fun x => (A x.1.1, B x.1.1, C x.1.1, D x.1.1, B x.2.1))
  let h80 := ent P2 (fun x => (A x.1.2, B x.2.1))
  let h81 := ent P2 (fun x => (A x.1.1, A x.1.2, B x.2.1))
  let h83 := ent P2 (fun x => (A x.1.1, B x.1.1, A x.1.2, B x.2.1))
  let h84 := ent P2 (fun x => (C x.1.1, A x.1.2, B x.2.1))
  let h85 := ent P2 (fun x => (A x.1.1, C x.1.1, A x.1.2, B x.2.1))
  let h86 := ent P2 (fun x => (B x.1.1, C x.1.1, A x.1.2, B x.2.1))
  let h87 := ent P2 (fun x => (A x.1.1, B x.1.1, C x.1.1, A x.1.2, B x.2.1))
  let h95 := ent P2 (fun x => (A x.1.1, B x.1.1, C x.1.1, D x.1.1, A x.1.2, B x.2.1))
  let h96 := ent P2 (fun x => (D x.1.2, B x.2.1))
  let h98 := ent P2 (fun x => (B x.1.1, D x.1.2, B x.2.1))
  let h100 := ent P2 (fun x => (C x.1.1, D x.1.2, B x.2.1))
  let h102 := ent P2 (fun x => (B x.1.1, C x.1.1, D x.1.2, B x.2.1))
  let h112 := ent P2 (fun x => (A x.1.2, D x.1.2, B x.2.1))
  let h114 := ent P2 (fun x => (B x.1.1, A x.1.2, D x.1.2, B x.2.1))
  let h118 := ent P2 (fun x => (B x.1.1, C x.1.1, A x.1.2, D x.1.2, B x.2.1))
  let h119 := ent P2 (fun x => (A x.1.1, B x.1.1, C x.1.1, A x.1.2, D x.1.2, B x.2.1))
  let h126 := ent P2 (fun x => (B x.1.1, C x.1.1, D x.1.1, A x.1.2, D x.1.2, B x.2.1))
  let h127 := ent P2 (fun x => (A x.1.1, B x.1.1, C x.1.1, D x.1.1, A x.1.2, D x.1.2, B x.2.1))
  let h128 := ent P3 (fun x => (B x.2.2.1))
  let h129 := ent P3 (fun x => (A x.1.1.1, B x.2.2.1))
  let h130 := ent P3 (fun x => (B x.1.1.1, B x.2.2.1))
  let h132 := ent P3 (fun x => (C x.1.1.1, B x.2.2.1))
  let h133 := ent P3 (fun x => (A x.1.1.1, C x.1.1.1, B x.2.2.1))
  let h134 := ent P3 (fun x => (B x.1.1.1, C x.1.1.1, B x.2.2.1))
  let h136 := ent P3 (fun x => (D x.1.1.1, B x.2.2.1))
  let h137 := ent P3 (fun x => (A x.1.1.1, D x.1.1.1, B x.2.2.1))
  let h138 := ent P3 (fun x => (B x.1.1.1, D x.1.1.1, B x.2.2.1))
  let h139 := ent P3 (fun x => (A x.1.1.1, B x.1.1.1, D x.1.1.1, B x.2.2.1))
  let h140 := ent P3 (fun x => (C x.1.1.1, D x.1.1.1, B x.2.2.1))
  let h141 := ent P3 (fun x => (A x.1.1.1, C x.1.1.1, D x.1.1.1, B x.2.2.1))
  let h142 := ent P3 (fun x => (B x.1.1.1, C x.1.1.1, D x.1.1.1, B x.2.2.1))
  let h143 := ent P3 (fun x => (A x.1.1.1, B x.1.1.1, C x.1.1.1, D x.1.1.1, B x.2.2.1))
  let h144 := ent P3 (fun x => (A x.1.1.2, B x.2.2.1))
  let h145 := ent P3 (fun x => (A x.1.1.1, A x.1.1.2, B x.2.2.1))
  let h147 := ent P3 (fun x => (A x.1.1.1, B x.1.1.1, A x.1.1.2, B x.2.2.1))
  let h148 := ent P3 (fun x => (C x.1.1.1, A x.1.1.2, B x.2.2.1))
  let h149 := ent P3 (fun x => (A x.1.1.1, C x.1.1.1, A x.1.1.2, B x.2.2.1))
  let h150 := ent P3 (fun x => (B x.1.1.1, C x.1.1.1, A x.1.1.2, B x.2.2.1))
  let h151 := ent P3 (fun x => (A x.1.1.1, B x.1.1.1, C x.1.1.1, A x.1.1.2, B x.2.2.1))
  let h157 := ent P3 (fun x => (A x.1.1.1, C x.1.1.1, D x.1.1.1, A x.1.1.2, B x.2.2.1))
  let h158 := ent P3 (fun x => (B x.1.1.1, C x.1.1.1, D x.1.1.1, A x.1.1.2, B x.2.2.1))
  let h159 := ent P3 (fun x => (A x.1.1.1, B x.1.1.1, C x.1.1.1, D x.1.1.1, A x.1.1.2, B x.2.2.1))
  let h160 := ent P3 (fun x => (D x.1.1.2, B x.2.2.1))
  let h162 := ent P3 (fun x => (B x.1.1.1, D x.1.1.2, B x.2.2.1))
  let h164 := ent P3 (fun x => (C x.1.1.1, D x.1.1.2, B x.2.2.1))
  let h165 := ent P3 (fun x => (A x.1.1.1, C x.1.1.1, D x.1.1.2, B x.2.2.1))
  let h176 := ent P3 (fun x => (A x.1.1.2, D x.1.1.2, B x.2.2.1))
  let h178 := ent P3 (fun x => (B x.1.1.1, A x.1.1.2, D x.1.1.2, B x.2.2.1))
  let h180 := ent P3 (fun x => (C x.1.1.1, A x.1.1.2, D x.1.1.2, B x.2.2.1))
  let h181 := ent P3 (fun x => (A x.1.1.1, C x.1.1.1, A x.1.1.2, D x.1.1.2, B x.2.2.1))
  let h182 := ent P3 (fun x => (B x.1.1.1, C x.1.1.1, A x.1.1.2, D x.1.1.2, B x.2.2.1))
  let h183 := ent P3 (fun x => (A x.1.1.1, B x.1.1.1, C x.1.1.1, A x.1.1.2, D x.1.1.2, B x.2.2.1))
  let h190 := ent P3 (fun x => (B x.1.1.1, C x.1.1.1, D x.1.1.1, A x.1.1.2, D x.1.1.2, B x.2.2.1))
  let h191 := ent P3 (fun x => (A x.1.1.1, B x.1.1.1, C x.1.1.1, D x.1.1.1, A x.1.1.2, D x.1.1.2,
      B x.2.2.1))
  let h215 := ent P3 (fun x => (A x.1.1.1, B x.1.1.1, C x.1.1.1, A x.1.1.2, B x.1.2.1, B x.2.2.1))
  let h247 := ent P3 (fun x => (A x.1.1.1, B x.1.1.1, C x.1.1.1, A x.1.1.2, D x.1.1.2, B x.1.2.1,
      B x.2.2.1))
  let h254 := ent P3 (fun x => (B x.1.1.1, C x.1.1.1, D x.1.1.1, A x.1.1.2, D x.1.1.2, B x.1.2.1,
      B x.2.2.1))
  let h255 := ent P3 (fun x => (A x.1.1.1, B x.1.1.1, C x.1.1.1, D x.1.1.1, A x.1.1.2, D x.1.1.2,
      B x.1.2.1, B x.2.2.1))
  have e1_1 : ent P1 (fun x => (A x.1)) = h1 := (Eq.trans (c1.entL (fun x => (A x))) rfl)
  have e1_2 : ent P2 (fun x => (A x.1.1)) = h1 := (Eq.trans (c2.entL (fun x => (A x.1)))
      (Eq.trans (c1.entL (fun x => (A x))) rfl))
  have e1_3 : ent P3 (fun x => (A x.1.1.1)) = h1 := (Eq.trans (c3.entL (fun x => (A x.1.1)))
      (Eq.trans (c2.entL (fun x => (A x.1))) (Eq.trans (c1.entL (fun x => (A x))) rfl)))
  have e2_1 : ent P1 (fun x => (B x.1)) = h2 := (Eq.trans (c1.entL (fun x => (B x))) rfl)
  have e2_2 : ent P2 (fun x => (B x.1.1)) = h2 := (Eq.trans (c2.entL (fun x => (B x.1)))
      (Eq.trans (c1.entL (fun x => (B x))) rfl))
  have e2_3 : ent P3 (fun x => (B x.1.1.1)) = h2 := (Eq.trans (c3.entL (fun x => (B x.1.1)))
      (Eq.trans (c2.entL (fun x => (B x.1))) (Eq.trans (c1.entL (fun x => (B x))) rfl)))
  have e3_1 : ent P1 (fun x => (A x.1, B x.1)) = h3 := (Eq.trans (c1.entL (fun x => (A x,
      B x))) rfl)
  have e4_1 : ent P1 (fun x => (C x.1)) = h4 := (Eq.trans (c1.entL (fun x => (C x))) rfl)
  have e5_1 : ent P1 (fun x => (A x.1, C x.1)) = h5 := (Eq.trans (c1.entL (fun x => (A x,
      C x))) rfl)
  have e5_2 : ent P2 (fun x => (A x.1.1, C x.1.1)) = h5 := (Eq.trans (c2.entL (fun x => (A x.1,
      C x.1))) (Eq.trans (c1.entL (fun x => (A x, C x))) rfl))
  have e6_1 : ent P1 (fun x => (B x.1, C x.1)) = h6 := (Eq.trans (c1.entL (fun x => (B x,
      C x))) rfl)
  have e7_1 : ent P1 (fun x => (A x.1, B x.1, C x.1)) = h7 := (Eq.trans (c1.entL (fun x => (A x,
      B x, C x))) rfl)
  have e7_2 : ent P2 (fun x => (A x.1.1, B x.1.1, C x.1.1)) = h7 := (Eq.trans (c2.entL (fun x =>
      (A x.1, B x.1, C x.1))) (Eq.trans (c1.entL (fun x => (A x, B x, C x))) rfl))
  have e9_2 : ent P2 (fun x => (A x.1.1, D x.1.1)) = h9 := (Eq.trans (c2.entL (fun x => (A x.1,
      D x.1))) (Eq.trans (c1.entL (fun x => (A x, D x))) rfl))
  have e9_3 : ent P3 (fun x => (A x.1.1.1, D x.1.1.1)) = h9 := (Eq.trans (c3.entL (fun x =>
      (A x.1.1, D x.1.1))) (Eq.trans (c2.entL (fun x => (A x.1, D x.1)))
      (Eq.trans (c1.entL (fun x => (A x, D x))) rfl)))
  have e10_2 : ent P2 (fun x => (B x.1.1, D x.1.1)) = h10 := (Eq.trans (c2.entL (fun x => (B x.1,
      D x.1))) (Eq.trans (c1.entL (fun x => (B x, D x))) rfl))
  have e10_3 : ent P3 (fun x => (B x.1.1.1, D x.1.1.1)) = h10 := (Eq.trans (c3.entL (fun x =>
      (B x.1.1, D x.1.1))) (Eq.trans (c2.entL (fun x => (B x.1, D x.1)))
      (Eq.trans (c1.entL (fun x => (B x, D x))) rfl)))
  have e11_2 : ent P2 (fun x => (A x.1.1, B x.1.1, D x.1.1)) = h11 := (Eq.trans (c2.entL (fun x =>
      (A x.1, B x.1, D x.1))) (Eq.trans (c1.entL (fun x => (A x, B x, D x))) rfl))
  have e11_3 : ent P3 (fun x => (A x.1.1.1, B x.1.1.1, D x.1.1.1)) = h11 :=
      (Eq.trans (c3.entL (fun x => (A x.1.1, B x.1.1, D x.1.1))) (Eq.trans (c2.entL (fun x =>
      (A x.1, B x.1, D x.1))) (Eq.trans (c1.entL (fun x => (A x, B x, D x))) rfl)))
  have e12_1 : ent P1 (fun x => (C x.1, D x.1)) = h12 := (Eq.trans (c1.entL (fun x => (C x,
      D x))) rfl)
  have e12_3 : ent P3 (fun x => (C x.1.1.1, D x.1.1.1)) = h12 := (Eq.trans (c3.entL (fun x =>
      (C x.1.1, D x.1.1))) (Eq.trans (c2.entL (fun x => (C x.1, D x.1)))
      (Eq.trans (c1.entL (fun x => (C x, D x))) rfl)))
  have e14_1 : ent P1 (fun x => (B x.1, C x.1, D x.1)) = h14 := (Eq.trans (c1.entL (fun x => (B x,
      C x, D x))) rfl)
  have e14_3 : ent P3 (fun x => (B x.1.1.1, C x.1.1.1, D x.1.1.1)) = h14 :=
      (Eq.trans (c3.entL (fun x => (B x.1.1, C x.1.1, D x.1.1))) (Eq.trans (c2.entL (fun x =>
      (B x.1, C x.1, D x.1))) (Eq.trans (c1.entL (fun x => (B x, C x, D x))) rfl)))
  have e15_1 : ent P1 (fun x => (A x.1, B x.1, C x.1, D x.1)) = h15 := (Eq.trans (c1.entL (fun x =>
      (A x, B x, C x, D x))) rfl)
  have e15_2 : ent P2 (fun x => (A x.1.1, B x.1.1, C x.1.1, D x.1.1)) = h15 :=
      (Eq.trans (c2.entL (fun x => (A x.1, B x.1, C x.1, D x.1))) (Eq.trans (c1.entL (fun x => (A x,
      B x, C x, D x))) rfl))
  have e15_3 : ent P3 (fun x => (A x.1.1.1, B x.1.1.1, C x.1.1.1, D x.1.1.1)) = h15 :=
      (Eq.trans (c3.entL (fun x => (A x.1.1, B x.1.1, C x.1.1, D x.1.1)))
      (Eq.trans (c2.entL (fun x => (A x.1, B x.1, C x.1, D x.1))) (Eq.trans (c1.entL (fun x => (A x,
      B x, C x, D x))) rfl)))
  have e16_2 : ent P2 (fun x => (A x.1.2)) = h16 := (Eq.trans (c2.entL (fun x => (A x.2))) rfl)
  have e16_3 : ent P3 (fun x => (A x.1.1.2)) = h16 := (Eq.trans (c3.entL (fun x => (A x.1.2)))
      (Eq.trans (c2.entL (fun x => (A x.2))) rfl))
  have e17_3 : ent P3 (fun x => (A x.1.1.1, A x.1.1.2)) = h17 := (Eq.trans (c3.entL (fun x =>
      (A x.1.1, A x.1.2))) (Eq.trans (c2.entL (fun x => (A x.1, A x.2))) rfl))
  have e20_2 : ent P2 (fun x => (C x.1.1, A x.1.2)) = h20 := (Eq.trans (c2.entL (fun x => (C x.1,
      A x.2))) rfl)
  have e21_2 : ent P2 (fun x => (A x.1.1, C x.1.1, A x.1.2)) = h21 := (Eq.trans (c2.entL (fun x =>
      (A x.1, C x.1, A x.2))) rfl)
  have e21_3 : ent P3 (fun x => (A x.1.1.1, C x.1.1.1, A x.1.1.2)) = h21 :=
      (Eq.trans (c3.entL (fun x => (A x.1.1, C x.1.1, A x.1.2))) (Eq.trans (c2.entL (fun x =>
      (A x.1, C x.1, A x.2))) rfl))
  have e22_2 : ent P2 (fun x => (B x.1.1, C x.1.1, A x.1.2)) = h22 := (Eq.trans (c2.entL (fun x =>
      (B x.1, C x.1, A x.2))) rfl)
  have e23_2 : ent P2 (fun x => (A x.1.1, B x.1.1, C x.1.1, A x.1.2)) = h23 :=
      (Eq.trans (c2.entL (fun x => (A x.1, B x.1, C x.1, A x.2))) rfl)
  have e23_3 : ent P3 (fun x => (A x.1.1.1, B x.1.1.1, C x.1.1.1, A x.1.1.2)) = h23 :=
      (Eq.trans (c3.entL (fun x => (A x.1.1, B x.1.1, C x.1.1, A x.1.2)))
      (Eq.trans (c2.entL (fun x => (A x.1, B x.1, C x.1, A x.2))) rfl))
  have e28_2 : ent P2 (fun x => (C x.1.1, D x.1.1, A x.1.2)) = h28 := (Eq.trans (c2.entL (fun x =>
      (C x.1, D x.1, A x.2))) rfl)
  have e31_2 : ent P2 (fun x => (A x.1.1, B x.1.1, C x.1.1, D x.1.1, A x.1.2)) = h31 :=
      (Eq.trans (c2.entL (fun x => (A x.1, B x.1, C x.1, D x.1, A x.2))) rfl)
  have e34_2 : ent P2 (fun x => (B x.1.1, D x.1.2)) = h34 := (Eq.trans (c2.entL (fun x => (B x.1,
      D x.2))) rfl)
  have e34_3 : ent P3 (fun x => (B x.1.1.1, D x.1.1.2)) = h34 := (Eq.trans (c3.entL (fun x =>
      (B x.1.1, D x.1.2))) (Eq.trans (c2.entL (fun x => (B x.1, D x.2))) rfl))
  have e36_2 : ent P2 (fun x => (C x.1.1, D x.1.2)) = h36 := (Eq.trans (c2.entL (fun x => (C x.1,
      D x.2))) rfl)
  have e36_3 : ent P3 (fun x => (C x.1.1.1, D x.1.1.2)) = h36 := (Eq.trans (c3.entL (fun x =>
      (C x.1.1, D x.1.2))) (Eq.trans (c2.entL (fun x => (C x.1, D x.2))) rfl))
  have e38_2 : ent P2 (fun x => (B x.1.1, C x.1.1, D x.1.2)) = h38 := (Eq.trans (c2.entL (fun x =>
      (B x.1, C x.1, D x.2))) rfl)
  have e48_2 : ent P2 (fun x => (A x.1.2, D x.1.2)) = h48 := (Eq.trans (c2.entL (fun x => (A x.2,
      D x.2))) rfl)
  have e48_3 : ent P3 (fun x => (A x.1.1.2, D x.1.1.2)) = h48 := (Eq.trans (c3.entL (fun x =>
      (A x.1.2, D x.1.2))) (Eq.trans (c2.entL (fun x => (A x.2, D x.2))) rfl))
  have e50_2 : ent P2 (fun x => (B x.1.1, A x.1.2, D x.1.2)) = h50 := (Eq.trans (c2.entL (fun x =>
      (B x.1, A x.2, D x.2))) rfl)
  have e50_3 : ent P3 (fun x => (B x.1.1.1, A x.1.1.2, D x.1.1.2)) = h50 :=
      (Eq.trans (c3.entL (fun x => (B x.1.1, A x.1.2, D x.1.2))) (Eq.trans (c2.entL (fun x =>
      (B x.1, A x.2, D x.2))) rfl))
  have e52_3 : ent P3 (fun x => (C x.1.1.1, A x.1.1.2, D x.1.1.2)) = h52 :=
      (Eq.trans (c3.entL (fun x => (C x.1.1, A x.1.2, D x.1.2))) (Eq.trans (c2.entL (fun x =>
      (C x.1, A x.2, D x.2))) rfl))
  have e54_2 : ent P2 (fun x => (B x.1.1, C x.1.1, A x.1.2, D x.1.2)) = h54 :=
      (Eq.trans (c2.entL (fun x => (B x.1, C x.1, A x.2, D x.2))) rfl)
  have e54_3 : ent P3 (fun x => (B x.1.1.1, C x.1.1.1, A x.1.1.2, D x.1.1.2)) = h54 :=
      (Eq.trans (c3.entL (fun x => (B x.1.1, C x.1.1, A x.1.2, D x.1.2)))
      (Eq.trans (c2.entL (fun x => (B x.1, C x.1, A x.2, D x.2))) rfl))
  have e62_3 : ent P3 (fun x => (B x.1.1.1, C x.1.1.1, D x.1.1.1, A x.1.1.2, D x.1.1.2)) = h62 :=
      (Eq.trans (c3.entL (fun x => (B x.1.1, C x.1.1, D x.1.1, A x.1.2, D x.1.2)))
      (Eq.trans (c2.entL (fun x => (B x.1, C x.1, D x.1, A x.2, D x.2))) rfl))
  have e63_3 : ent P3 (fun x => (A x.1.1.1, B x.1.1.1, C x.1.1.1, D x.1.1.1, A x.1.1.2,
      D x.1.1.2)) = h63 := (Eq.trans (c3.entL (fun x => (A x.1.1, B x.1.1, C x.1.1, D x.1.1,
      A x.1.2, D x.1.2))) (Eq.trans (c2.entL (fun x => (A x.1, B x.1, C x.1, D x.1, A x.2,
      D x.2))) rfl))
  have e87_3 : ent P3 (fun x => (A x.1.1.1, B x.1.1.1, C x.1.1.1, A x.1.1.2, B x.1.2.1)) = h87 :=
      (Eq.trans (c3.entL (fun x => (A x.1.1, B x.1.1, C x.1.1, A x.1.2, B x.2.1))) rfl)
  have e119_3 : ent P3 (fun x => (A x.1.1.1, B x.1.1.1, C x.1.1.1, A x.1.1.2, D x.1.1.2,
      B x.1.2.1)) = h119 := (Eq.trans (c3.entL (fun x => (A x.1.1, B x.1.1, C x.1.1, A x.1.2,
      D x.1.2, B x.2.1))) rfl)
  have e126_3 : ent P3 (fun x => (B x.1.1.1, C x.1.1.1, D x.1.1.1, A x.1.1.2, D x.1.1.2,
      B x.1.2.1)) = h126 := (Eq.trans (c3.entL (fun x => (B x.1.1, C x.1.1, D x.1.1, A x.1.2,
      D x.1.2, B x.2.1))) rfl)
  have e127_3 : ent P3 (fun x => (A x.1.1.1, B x.1.1.1, C x.1.1.1, D x.1.1.1, A x.1.1.2, D x.1.1.2,
      B x.1.2.1)) = h127 := (Eq.trans (c3.entL (fun x => (A x.1.1, B x.1.1, C x.1.1, D x.1.1,
      A x.1.2, D x.1.2, B x.2.1))) rfl)
  have r0 : h54 + h15 - h6 - h63 = 0 := by
    have H := c1.ci (f := (fun x => (A x, B x, C x, D x))) (g := (fun x => (A x, B x, C x, D x)))
        (by intro x _ y _ e; clear * - e; simp only [Prod.mk.injEq] at e ⊢; grind only)
        (by intro x _ y _ e; clear * - e; simp only [Prod.mk.injEq] at e ⊢; grind only)
    have hg : h54 = ent P0 (fun x => (A x, B x, C x, D x)) := by
      refine Eq.trans ?_ (c1.entR (fun x => (A x, B x, C x, D x)))
      apply ent_eq_of_equiv; intro x hx y hy
      have u := (c1.mem x hx).2.2; have v := (c1.mem y hy).2.2
      clear * - u v; simp only [Prod.mk.injEq] at u v ⊢; grind only
    have hj : h63 = ent P1 (fun x => ((A x.1, B x.1, C x.1, D x.1), (A x.2, B x.2, C x.2,
        D x.2))) := by
      apply ent_eq_of_equiv; intro x hx y hy
      have u := (c1.mem x hx).2.2; have v := (c1.mem y hy).2.2
      clear * - u v; simp only [Prod.mk.injEq] at u v ⊢; grind only
    rw [hg, hj, add_comm]; exact H
  have r3 : h50 - h11 = 0 := by
    rw [sub_eq_zero]
    refine Eq.trans ?_ (Eq.trans (c1.entR (fun x => (A x, B x, D x))) rfl)
    apply ent_eq_of_equiv; intro x hx y hy
    have u := (c1.mem x hx).2.2; have v := (c1.mem y hy).2.2
    clear * - u v; simp only [Prod.mk.injEq] at u v ⊢; grind only
  have r4 : h48 - h9 = 0 := by
    rw [sub_eq_zero]
    refine Eq.trans ?_ (Eq.trans (c1.entR (fun x => (A x, D x))) rfl)
    apply ent_eq_of_equiv; intro x hx y hy
    have u := (c1.mem x hx).2.2; have v := (c1.mem y hy).2.2
    clear * - u v; simp only [Prod.mk.injEq] at u v ⊢
  have r6 : h36 - h12 = 0 := by
    rw [sub_eq_zero]
    refine Eq.trans ?_ (Eq.trans (c1.entR (fun x => (C x, D x))) rfl)
    apply ent_eq_of_equiv; intro x hx y hy
    have u := (c1.mem x hx).2.2; have v := (c1.mem y hy).2.2
    clear * - u v; simp only [Prod.mk.injEq] at u v ⊢; grind only
  have r7 : h34 - h10 = 0 := by
    rw [sub_eq_zero]
    refine Eq.trans ?_ (Eq.trans (c1.entR (fun x => (B x, D x))) rfl)
    apply ent_eq_of_equiv; intro x hx y hy
    have u := (c1.mem x hx).2.2; have v := (c1.mem y hy).2.2
    clear * - u v; simp only [Prod.mk.injEq] at u v ⊢; grind only
  have r9 : h22 - h7 = 0 := by
    rw [sub_eq_zero]
    refine Eq.trans ?_ (Eq.trans (c1.entR (fun x => (A x, B x, C x))) rfl)
    apply ent_eq_of_equiv; intro x hx y hy
    have u := (c1.mem x hx).2.2; have v := (c1.mem y hy).2.2
    clear * - u v; simp only [Prod.mk.injEq] at u v ⊢; grind only
  have r10 : h20 - h5 = 0 := by
    rw [sub_eq_zero]
    refine Eq.trans ?_ (Eq.trans (c1.entR (fun x => (A x, C x))) rfl)
    apply ent_eq_of_equiv; intro x hx y hy
    have u := (c1.mem x hx).2.2; have v := (c1.mem y hy).2.2
    clear * - u v; simp only [Prod.mk.injEq] at u v ⊢; grind only
  have r11 : h18 - h3 = 0 := by
    rw [sub_eq_zero]
    refine Eq.trans ?_ (Eq.trans (c1.entR (fun x => (A x, B x))) rfl)
    apply ent_eq_of_equiv; intro x hx y hy
    have u := (c1.mem x hx).2.2; have v := (c1.mem y hy).2.2
    clear * - u v; simp only [Prod.mk.injEq] at u v ⊢; grind only
  have r12 : h16 - h1 = 0 := by
    rw [sub_eq_zero]
    refine Eq.trans ?_ (Eq.trans (c1.entR (fun x => (A x))) rfl)
    apply ent_eq_of_equiv; intro x hx y hy
    have u := (c1.mem x hx).2.2; have v := (c1.mem y hy).2.2
    clear * - u v; simp only [Prod.mk.injEq] at u v ⊢
  have r13 : h85 + h63 - h21 - h127 = 0 := by
    have H := c2.ci (f := (fun x => (A x.1, B x.1, C x.1, D x.1, A x.2, D x.2))) (g := (fun x =>
        (A x.1, B x.1, C x.1, A x.2)))
        (by intro x _ y _ e; clear * - e; simp only [Prod.mk.injEq] at e ⊢; grind only)
        (by intro x _ y _ e; clear * - e; simp only [Prod.mk.injEq] at e ⊢; grind only)
    have hg : h85 = ent P1 (fun x => (A x.1, B x.1, C x.1, A x.2)) := by
      refine Eq.trans ?_ (c2.entR (fun x => (A x.1, B x.1, C x.1, A x.2)))
      apply ent_eq_of_equiv; intro x hx y hy
      have u := (c2.mem x hx).2.2; have v := (c2.mem y hy).2.2
      clear * - u v; simp only [Prod.mk.injEq] at u v ⊢; grind only
    have hj : h127 = ent P2 (fun x => ((A x.1.1, B x.1.1, C x.1.1, D x.1.1, A x.1.2, D x.1.2),
        (A x.2.1, B x.2.1, C x.2.1, A x.2.2))) := by
      apply ent_eq_of_equiv; intro x hx y hy
      have u := (c2.mem x hx).2.2; have v := (c2.mem y hy).2.2
      clear * - u v; simp only [Prod.mk.injEq] at u v ⊢; grind only
    rw [hg, hj, add_comm]; exact H
  have r14 : h85 - h23 = 0 := by
    rw [sub_eq_zero]
    refine Eq.trans ?_ (Eq.trans (c2.entR (fun x => (A x.1, B x.1, C x.1, A x.2))) rfl)
    apply ent_eq_of_equiv; intro x hx y hy
    have u := (c2.mem x hx).2.2; have v := (c2.mem y hy).2.2
    clear * - u v; simp only [Prod.mk.injEq] at u v ⊢; grind only
  have r15 : h84 - h22 = 0 := by
    rw [sub_eq_zero]
    refine Eq.trans ?_ (Eq.trans (c2.entR (fun x => (B x.1, C x.1, A x.2))) rfl)
    apply ent_eq_of_equiv; intro x hx y hy
    have u := (c2.mem x hx).2.2; have v := (c2.mem y hy).2.2
    clear * - u v; simp only [Prod.mk.injEq] at u v ⊢; grind only
  have r16 : h81 - h19 = 0 := by
    rw [sub_eq_zero]
    refine Eq.trans ?_ (Eq.trans (c2.entR (fun x => (A x.1, B x.1, A x.2))) rfl)
    apply ent_eq_of_equiv; intro x hx y hy
    have u := (c2.mem x hx).2.2; have v := (c2.mem y hy).2.2
    clear * - u v; simp only [Prod.mk.injEq] at u v ⊢; grind only
  have r17 : h80 - h18 = 0 := by
    rw [sub_eq_zero]
    refine Eq.trans ?_ (Eq.trans (c2.entR (fun x => (B x.1, A x.2))) rfl)
    apply ent_eq_of_equiv; intro x hx y hy
    have u := (c2.mem x hx).2.2; have v := (c2.mem y hy).2.2
    clear * - u v; simp only [Prod.mk.injEq] at u v ⊢; grind only
  have r18 : h69 - h7 = 0 := by
    rw [sub_eq_zero]
    refine Eq.trans ?_ (Eq.trans (c2.entR (fun x => (A x.1, B x.1, C x.1))) e7_1)
    apply ent_eq_of_equiv; intro x hx y hy
    have u := (c2.mem x hx).2.2; have v := (c2.mem y hy).2.2
    clear * - u v; simp only [Prod.mk.injEq] at u v ⊢; grind only
  have r19 : h68 - h6 = 0 := by
    rw [sub_eq_zero]
    refine Eq.trans ?_ (Eq.trans (c2.entR (fun x => (B x.1, C x.1))) e6_1)
    apply ent_eq_of_equiv; intro x hx y hy
    have u := (c2.mem x hx).2.2; have v := (c2.mem y hy).2.2
    clear * - u v; simp only [Prod.mk.injEq] at u v ⊢; grind only
  have r20 : h65 - h3 = 0 := by
    rw [sub_eq_zero]
    refine Eq.trans ?_ (Eq.trans (c2.entR (fun x => (A x.1, B x.1))) e3_1)
    apply ent_eq_of_equiv; intro x hx y hy
    have u := (c2.mem x hx).2.2; have v := (c2.mem y hy).2.2
    clear * - u v; simp only [Prod.mk.injEq] at u v ⊢; grind only
  have r21 : h64 - h2 = 0 := by
    rw [sub_eq_zero]
    refine Eq.trans ?_ (Eq.trans (c2.entR (fun x => (B x.1))) e2_1)
    apply ent_eq_of_equiv; intro x hx y hy
    have u := (c2.mem x hx).2.2; have v := (c2.mem y hy).2.2
    clear * - u v; simp only [Prod.mk.injEq] at u v ⊢
  have r22 : h147 + h127 - h19 - h255 = 0 := by
    have H := c3.ci (f := (fun x => (A x.1.1, B x.1.1, C x.1.1, D x.1.1, A x.1.2, D x.1.2,
        B x.2.1))) (g := (fun x => (A x.1.1, B x.1.1, A x.1.2, B x.2.1)))
        (by intro x _ y _ e; clear * - e; simp only [Prod.mk.injEq] at e ⊢; grind only)
        (by intro x _ y _ e; clear * - e; simp only [Prod.mk.injEq] at e ⊢; grind only)
    have hg : h147 = ent P2 (fun x => (A x.1.1, B x.1.1, A x.1.2, B x.2.1)) := by
      refine Eq.trans ?_ (c3.entR (fun x => (A x.1.1, B x.1.1, A x.1.2, B x.2.1)))
      apply ent_eq_of_equiv; intro x hx y hy
      have u := (c3.mem x hx).2.2; have v := (c3.mem y hy).2.2
      clear * - u v; simp only [Prod.mk.injEq] at u v ⊢; grind only
    have hj : h255 = ent P3 (fun x => ((A x.1.1.1, B x.1.1.1, C x.1.1.1, D x.1.1.1, A x.1.1.2,
        D x.1.1.2, B x.1.2.1), (A x.2.1.1, B x.2.1.1, A x.2.1.2, B x.2.2.1))) := by
      apply ent_eq_of_equiv; intro x hx y hy
      have u := (c3.mem x hx).2.2; have v := (c3.mem y hy).2.2
      clear * - u v; simp only [Prod.mk.injEq] at u v ⊢; grind only
    have hz : ent P2 (fun x => (A x.1.1, B x.1.1, A x.1.2)) = h19 := c2.entL (fun x => (A x.1,
        B x.1, A x.2))
    rw [hz] at H
    rw [hg, hj, add_comm]; exact H
  have r23 : h147 - h83 = 0 := by
    rw [sub_eq_zero]
    refine Eq.trans ?_ (Eq.trans (c3.entR (fun x => (A x.1.1, B x.1.1, A x.1.2, B x.2.1))) rfl)
    apply ent_eq_of_equiv; intro x hx y hy
    have u := (c3.mem x hx).2.2; have v := (c3.mem y hy).2.2
    clear * - u v; simp only [Prod.mk.injEq] at u v ⊢; grind only
  have r25 : h145 - h81 = 0 := by
    rw [sub_eq_zero]
    refine Eq.trans ?_ (Eq.trans (c3.entR (fun x => (A x.1.1, A x.1.2, B x.2.1))) rfl)
    apply ent_eq_of_equiv; intro x hx y hy
    have u := (c3.mem x hx).2.2; have v := (c3.mem y hy).2.2
    clear * - u v; simp only [Prod.mk.injEq] at u v ⊢; grind only
  have r26 : h144 - h80 = 0 := by
    rw [sub_eq_zero]
    refine Eq.trans ?_ (Eq.trans (c3.entR (fun x => (A x.1.2, B x.2.1))) rfl)
    apply ent_eq_of_equiv; intro x hx y hy
    have u := (c3.mem x hx).2.2; have v := (c3.mem y hy).2.2
    clear * - u v; simp only [Prod.mk.injEq] at u v ⊢; grind only
  have r28 : h130 - h66 = 0 := by
    rw [sub_eq_zero]
    refine Eq.trans ?_ (Eq.trans (c3.entR (fun x => (B x.1.1, B x.2.1))) rfl)
    apply ent_eq_of_equiv; intro x hx y hy
    have u := (c3.mem x hx).2.2; have v := (c3.mem y hy).2.2
    clear * - u v; simp only [Prod.mk.injEq] at u v ⊢; grind only
  have r29 : h129 - h65 = 0 := by
    rw [sub_eq_zero]
    refine Eq.trans ?_ (Eq.trans (c3.entR (fun x => (A x.1.1, B x.2.1))) rfl)
    apply ent_eq_of_equiv; intro x hx y hy
    have u := (c3.mem x hx).2.2; have v := (c3.mem y hy).2.2
    clear * - u v; simp only [Prod.mk.injEq] at u v ⊢; grind only
  have r30 : h128 - h64 = 0 := by
    rw [sub_eq_zero]
    refine Eq.trans ?_ (Eq.trans (c3.entR (fun x => (B x.2.1))) rfl)
    apply ent_eq_of_equiv; intro x hx y hy
    have u := (c3.mem x hx).2.2; have v := (c3.mem y hy).2.2
    clear * - u v; simp only [Prod.mk.injEq] at u v ⊢
  have r57 : 0 ≤ h181 + h182 - h180 - h183 := by
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r65 : 0 ≤ h149 + h150 - h148 - h151 := by
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r68 : 0 ≤ h137 + h138 - h136 - h139 := by
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r93 : 0 ≤ h37 + h38 - h36 - h39 := by
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r153 : 0 ≤ h51 + h54 - h50 - h55 := by
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r252 : 0 ≤ h165 + h180 - h164 - h181 := by
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r262 : 0 ≤ h129 + h144 - h128 - h145 := by
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r279 : 0 ≤ h47 + h62 - h46 - h63 := by
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r283 : 0 ≤ h39 + h54 - h38 - h55 := by
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r292 : 0 ≤ h5 + h20 - h4 - h21 := by
    rw [← e5_1, ← e4_1]
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r324 : 0 ≤ h133 + h164 - h132 - h165 := by
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r331 : 0 ≤ h87 + h118 - h86 - h119 := by
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r347 : 0 ≤ h23 + h54 - h22 - h55 := by
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r350 : 0 ≤ h17 + h48 - h16 - h49 := by
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r351 : 0 ≤ h15 + h46 - h14 - h47 := by
    rw [← e15_1, ← e14_1]
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r357 : 0 ≤ h3 + h34 - h2 - h35 := by
    rw [← e3_1, ← e2_1]
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r423 : 0 ≤ h127 + h254 - h126 - h255 := by
    rw [← e127_3, ← e126_3]
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r638 : 0 ≤ h162 + h176 - h160 - h178 := by
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r639 : 0 ≤ h143 + h157 - h141 - h159 := by
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r644 : 0 ≤ h134 + h148 - h132 - h150 := by
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r654 : 0 ≤ h98 + h112 - h96 - h114 := by
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r669 : 0 ≤ h35 + h49 - h33 - h51 := by
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r672 : 0 ≤ h14 + h28 - h12 - h30 := by
    rw [← e14_1, ← e12_1]
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r788 : 0 ≤ h38 + h100 - h36 - h102 := by
    rw [← e38_2, ← e36_2]
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r796 : 0 ≤ h22 + h84 - h20 - h86 := by
    rw [← e22_2, ← e20_2]
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r803 : 0 ≤ h7 + h69 - h5 - h71 := by
    rw [← e7_2, ← e5_2]
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r844 : 0 ≤ h54 + h180 - h52 - h182 := by
    rw [← e54_3, ← e52_3]
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r864 : 0 ≤ h14 + h140 - h12 - h142 := by
    rw [← e14_3, ← e12_3]
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r902 : 0 ≤ h132 + h136 - h128 - h140 := by
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r979 : 0 ≤ h71 + h83 - h67 - h87 := by
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r1030 : 0 ≤ h132 + h160 - h128 - h164 := by
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r1046 : 0 ≤ h68 + h96 - h64 - h100 := by
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r1061 : 0 ≤ h5 + h33 - h1 - h37 := by
    rw [← e5_1, ← e1_1]
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r1100 : 0 ≤ h54 + h114 - h50 - h118 := by
    rw [← e54_2, ← e50_2]
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r1119 : 0 ≤ h15 + h75 - h11 - h79 := by
    rw [← e15_2, ← e11_2]
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r1164 : 0 ≤ h54 + h178 - h50 - h182 := by
    rw [← e54_3, ← e50_3]
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r1181 : 0 ≤ h21 + h145 - h17 - h149 := by
    rw [← e21_3, ← e17_3]
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r1183 : 0 ≤ h15 + h139 - h11 - h143 := by
    rw [← e15_3, ← e11_3]
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r1216 : 0 ≤ h142 + h150 - h134 - h158 := by
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r1217 : 0 ≤ h141 + h149 - h133 - h157 := by
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r1231 : 0 ≤ h79 + h87 - h71 - h95 := by
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r1239 : 0 ≤ h47 + h55 - h39 - h63 := by
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r1247 : 0 ≤ h15 + h23 - h7 - h31 := by
    rw [← e15_1, ← e7_1]
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r1271 : 0 ≤ h159 + h183 - h151 - h191 := by
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r1272 : 0 ≤ h158 + h182 - h150 - h190 := by
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r1287 : 0 ≤ h95 + h119 - h87 - h127 := by
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r1304 : 0 ≤ h30 + h54 - h22 - h62 := by
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r1311 : 0 ≤ h15 + h39 - h7 - h47 := by
    rw [← e15_1, ← e7_1]
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r1367 : 0 ≤ h31 + h87 - h23 - h95 := by
    rw [← e31_2, ← e23_2]
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r1380 : 0 ≤ h10 + h66 - h2 - h74 := by
    rw [← e10_2, ← e2_2]
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r1383 : 0 ≤ h127 + h247 - h119 - h255 := by
    rw [← e127_3, ← e119_3]
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r1444 : 0 ≤ h10 + h130 - h2 - h138 := by
    rw [← e10_3, ← e2_3]
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r1445 : 0 ≤ h9 + h129 - h1 - h137 := by
    rw [← e9_3, ← e1_3]
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r1552 : 0 ≤ h54 + h102 - h38 - h118 := by
    rw [← e54_2, ← e38_2]
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r1618 : 0 ≤ h52 + h164 - h36 - h180 := by
    rw [← e52_3, ← e36_3]
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r1680 : 0 ≤ h54 + h86 - h22 - h118 := by
    rw [← e54_2, ← e22_2]
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r1686 : 0 ≤ h48 + h80 - h16 - h112 := by
    rw [← e48_2, ← e16_2]
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r1700 : 0 ≤ h34 + h66 - h2 - h98 := by
    rw [← e34_2, ← e2_2]
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r1711 : 0 ≤ h119 + h215 - h87 - h247 := by
    rw [← e119_3, ← e87_3]
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r1750 : 0 ≤ h48 + h144 - h16 - h176 := by
    rw [← e48_3, ← e16_3]
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r1764 : 0 ≤ h34 + h130 - h2 - h162 := by
    rw [← e34_3, ← e2_3]
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r1767 : 0 ≤ h127 + h191 - h63 - h255 := by
    rw [← e127_3, ← e63_3]
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r1768 : 0 ≤ h126 + h190 - h62 - h254 := by
    rw [← e126_3, ← e62_3]
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have r1807 : 0 ≤ h87 + h151 - h23 - h215 := by
    rw [← e87_3, ← e23_3]
    apply submod_join <;> intro x _ y _ <;> clear * - <;> simp only [Prod.mk.injEq] <;> grind only
  have input : 0 ≤ form k p q r h1 h66 h20 h67 h21 h86 h87 h9 h74 h75 h28 := by
    have cut := h P2 (fun x => (A x.1.1)) (fun x => (B x.1.1, B x.2.1)) (fun x => (C x.1.1,
        A x.1.2)) (fun x => (D x.1.1))
    unfold value at cut
    have f0 : ent P2 (fun x => (A x.1.1)) = h1 := e1_2
    have f1 : ent P2 (fun x => (B x.1.1, B x.2.1)) = h66 := by
      refine Eq.trans ?_ (show ent P2 (fun x => (B x.1.1, B x.2.1)) = h66 from rfl)
      apply ent_eq_of_equiv; intro x _ y _; clear * -; simp only [Prod.mk.injEq]
    have f2 : ent P2 (fun x => (C x.1.1, A x.1.2)) = h20 := by
      refine Eq.trans ?_ e20_2
      apply ent_eq_of_equiv; intro x _ y _; clear * -; simp only [Prod.mk.injEq]
    have f3 : ent P2 (fun x => ((A x.1.1), (B x.1.1, B x.2.1))) = h67 := by
      refine Eq.trans ?_ (show ent P2 (fun x => (A x.1.1, B x.1.1, B x.2.1)) = h67 from rfl)
      apply ent_eq_of_equiv; intro x _ y _; clear * -; simp only [Prod.mk.injEq]
    have f4 : ent P2 (fun x => ((A x.1.1), (C x.1.1, A x.1.2))) = h21 := by
      refine Eq.trans ?_ e21_2
      apply ent_eq_of_equiv; intro x _ y _; clear * -; simp only [Prod.mk.injEq]
    have f5 : ent P2 (fun x => ((B x.1.1, B x.2.1), (C x.1.1, A x.1.2))) = h86 := by
      refine Eq.trans ?_ (show ent P2 (fun x => (B x.1.1, C x.1.1, A x.1.2, B x.2.1)) =
          h86 from rfl)
      apply ent_eq_of_equiv; intro x _ y _; clear * -; simp only [Prod.mk.injEq]; grind only
    have f6 : ent P2 (fun x => ((A x.1.1), (B x.1.1, B x.2.1), (C x.1.1, A x.1.2))) = h87 := by
      refine Eq.trans ?_ (show ent P2 (fun x => (A x.1.1, B x.1.1, C x.1.1, A x.1.2, B x.2.1)) =
          h87 from rfl)
      apply ent_eq_of_equiv; intro x _ y _; clear * -; simp only [Prod.mk.injEq]; grind only
    have f7 : ent P2 (fun x => ((A x.1.1), (D x.1.1))) = h9 := by
      refine Eq.trans ?_ e9_2
      apply ent_eq_of_equiv; intro x _ y _; clear * -; simp only [Prod.mk.injEq]
    have f8 : ent P2 (fun x => ((B x.1.1, B x.2.1), (D x.1.1))) = h74 := by
      refine Eq.trans ?_ (show ent P2 (fun x => (B x.1.1, D x.1.1, B x.2.1)) = h74 from rfl)
      apply ent_eq_of_equiv; intro x _ y _; clear * -; simp only [Prod.mk.injEq]; grind only
    have f9 : ent P2 (fun x => ((A x.1.1), (B x.1.1, B x.2.1), (D x.1.1))) = h75 := by
      refine Eq.trans ?_ (show ent P2 (fun x => (A x.1.1, B x.1.1, D x.1.1, B x.2.1)) =
          h75 from rfl)
      apply ent_eq_of_equiv; intro x _ y _; clear * -; simp only [Prod.mk.injEq]; grind only
    have f10 : ent P2 (fun x => ((C x.1.1, A x.1.2), (D x.1.1))) = h28 := by
      refine Eq.trans ?_ e28_2
      apply ent_eq_of_equiv; intro x _ y _; clear * -; simp only [Prod.mk.injEq]; grind only
    rw [f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10] at cut
    exact cut
  have result := account k p q r hk hp hq hr h1 h2 h3 h4 h5 h6 h7 h9 h10 h11 h12 h14 h15 h16 h17 h18
      h19 h20 h21 h22 h23 h28 h30 h31 h33 h34 h35 h36 h37 h38 h39 h46 h47 h48 h49 h50 h51 h52 h54
      h55 h62 h63 h64 h65 h66 h67 h68 h69 h71 h74 h75 h79 h80 h81 h83 h84 h85 h86 h87 h95 h96 h98
      h100 h102 h112 h114 h118 h119 h126 h127 h128 h129 h130 h132 h133 h134 h136 h137 h138 h139 h140
      h141 h142 h143 h144 h145 h147 h148 h149 h150 h151 h157 h158 h159 h160 h162 h164 h165 h176 h178
      h180 h181 h182 h183 h190 h191 h215 h247 h254 h255
    r0 r3 r4 r6 r7 r9 r10 r11 r12 r13 r14 r15 r16 r17 r18 r19 r20 r21 r22 r23 r25 r26 r28 r29 r30
        r57 r65 r68 r93 r153 r252 r262 r279 r283 r292 r324 r331 r347 r350 r351 r357 r423 r638 r639
        r644 r654 r669 r672 r788 r796 r803 r844 r864 r902 r979 r1030 r1046 r1061 r1100 r1119 r1164
        r1181 r1183 r1216 r1217 r1231 r1239 r1247 r1271 r1272 r1287 r1304 r1311 r1367 r1380 r1383
        r1444 r1445 r1552 r1618 r1680 r1686 r1700 r1711 r1750 r1764 r1767 r1768 r1807 input
  exact nonneg_of_mul_nonneg_right result (by norm_num : (0 : ℝ) < 2)

end C3b.Cuts
