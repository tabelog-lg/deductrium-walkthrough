- [第一章 命题逻辑](https://hedgedoc.envs.net/IU_LnfotQT2iZjdZId9YFw)
- [第二章 一阶逻辑](https://hedgedoc.envs.net/L8W6ggVbSAOvS451Gs6PHw)
- [第三章 皮亚诺算术](https://hedgedoc.envs.net/oFtjqCXESCirxALGiuvRbw)
- [第四章 ZFC](https://hedgedoc.envs.net/ljOPRep8Qi6hXUek3BvMSg)
- [第五章 数系](https://hedgedoc.envs.net/zvcyamTRRwaRHnGHfEh2kQ)
- [第六章 类型论Σ依赖和前后](https://hedgedoc.envs.net/VlrYi5xMRxqt1FsZgqX_5A)
- [第七章 类型论W良基树前后](https://hedgedoc.envs.net/swx1zhnqS1ShQBuEbePFNQ)
- [第八章 同伦类型论(第1部分)](https://hedgedoc.envs.net/sCGKhuBrSzyRVRMCHG_X1g)
- [第八章 同伦类型论(第2部分)](https://hedgedoc.envs.net/H0kQsIfGQYSLwB-WUnLYxQ)
- [附录](https://hedgedoc.envs.net/h0sDOLJdRUy0TUkqEKNT3g)


# Deductrium 攻略 · 良序定理(选择公理的应用)

## 前言

良序定理: **任意集合都能被某个关系良序化**。在 ZFC 里它与选择公理等价。
本攻略按"能被游戏逐步验证"的顺序编排：先定义用到的自定义符号，再按依赖顺序证明 134 条引理，最后证良序定理本身。

- 前置: 游戏自带的公理与定义（`a1`、`aExt`、`d{@|}` 等）列在最后一篇，可直接使用;
- 记法: `d` 应用规则, `hyp` 引入假设, `m` 把当前定理表录制成宏; 数字是定理编号, 负数表示从定理表末尾向前数;
- 符号定义用元规则 `mf`(定义函数) 与 `mprd`(定义谓词) 写成, 命令会直接生成对应的 `d…` 定理;
- `$` 开头的是替换变量, `#` 开头的是局部变量; 正文里的 `$` 已转义为 `\$`, 不会触发公式渲染(代码块内为原文);
- 不列游戏自带的内置宏; 个别你没解锁的内置宏, 已换成你录制的等价定理。

> 共 6 篇：第 1 篇是 21 条符号定义与开头若干定理，第 1～5 篇依次是 134 条定理（第 134 条即良序定理），第 6 篇是游戏自带的公理与定义。

## 目录

- [符号定义](#符号定义)
- [定理栈](#定理栈)
- 第 1 篇：符号定义 ～ 69. strans@t
- 第 2 篇：sapply_restr ～ 99. sapplyU2
- 第 3 篇：senumE_lim ～ 119. sEquiv
- 第 4 篇：sbiject_Equiv ～ 132. sEquiv_biject
- 第 5 篇：sEquiv_Well ～ 134. sWell_all
- 第 6 篇：游戏自带的公理与定义

## 符号定义

这些符号游戏里没有, 是新定义的; 每条都用元规则生成, 命令可以直接粘贴执行。

- [dvoneval](#dvoneval)（第 1 篇）
- [dvispair](#dvispair)（第 1 篇）
- [dvisrel](#dvisrel)（第 1 篇）
- [dvisfunc](#dvisfunc)（第 1 篇）
- [dftorel](#dftorel)（第 1 篇）
- [dfdom](#dfdom)（第 1 篇）
- [dvfuncon](#dvfuncon)（第 1 篇）
- [dfchoice](#dfchoice)（第 1 篇）
- [dfrestr](#dfrestr)（第 1 篇）
- [dfrange](#dfrange)（第 1 篇）
- [dfimage](#dfimage)（第 1 篇）
- [dfapply](#dfapply)（第 1 篇）
- [dvenum](#dvenum)（第 1 篇）
- [dvtrans](#dvtrans)（第 1 篇）
- [dvord](#dvord)（第 1 篇）
- [dfenumeration](#dfenumeration)（第 1 篇）
- [dfrelinv](#dfrelinv)（第 1 篇）
- [dvbiject](#dvbiject)（第 1 篇）
- [dford_min](#dford_min)（第 1 篇）
- [dvsucc_ord](#dvsucc_ord)（第 1 篇）
- [dvlim_ord](#dvlim_ord)（第 1 篇）

## 定理栈

按**证明顺序**排列：每条定理只依赖前面已经证过的定理。括号里是所在篇。

1. [s&mp](#s%26mp)（第 1 篇）
2. [strans](#strans)（第 1 篇）
3. [sord](#sord)（第 1 篇）
4. [s=r<](#s%3Dr%3C)（第 1 篇）
5. [s<U](#s%3CU)（第 1 篇）
6. [s<i](#s%3Ci)（第 1 篇）
7. [stransS](#stransS)（第 1 篇）
8. [sordS](#sordS)（第 1 篇）
9. [s{..}2](#s%7B..%7D2)（第 1 篇）
10. [s{..}1](#s%7B..%7D1)（第 1 篇）
11. [s=n{}](#s%3Dn%7B%7D)（第 1 篇）
12. [sn@@self](#sn%40%40self)（第 1 篇）
13. [sn@@@self](#sn%40%40%40self)（第 1 篇）
14. [sord@ord](#sord%40ord)（第 1 篇）
15. [sordind](#sordind)（第 1 篇）
16. [sfuncon](#sfuncon)（第 1 篇）
17. [sisfunc](#sisfunc)（第 1 篇）
18. [sispair](#sispair)（第 1 篇）
19. [sispair_pair](#sispair_pair)（第 1 篇）
20. [sisrel](#sisrel)（第 1 篇）
21. [sisrel_pair](#sisrel_pair)（第 1 篇）
22. [s{.}=e](#s%7B.%7D%3De)（第 1 篇）
23. [s{.=..}](#s%7B.%3D..%7D)（第 1 篇）
24. [s()1](#s%28%291)（第 1 篇）
25. [s{..}s](#s%7B..%7Ds)（第 1 篇）
26. [s{..}i](#s%7B..%7Di)（第 1 篇）
27. [s{..}t](#s%7B..%7Dt)（第 1 篇）
28. [s()2](#s%28%292)（第 1 篇）
29. [sE=](#sE%3D)（第 1 篇）
30. [sRel](#sRel)（第 1 篇）
31. [soneval](#soneval)（第 1 篇）
32. [soneval{.}](#soneval%7B.%7D)（第 1 篇）
33. [sisfunc_pair](#sisfunc_pair)（第 1 篇）
34. [sE!id](#sE%21id)（第 1 篇）
35. [sext](#sext)（第 1 篇）
36. [sdom](#sdom)（第 1 篇）
37. [storel](#storel)（第 1 篇）
38. [sPr1](#sPr1)（第 1 篇）
39. [sdom_pair](#sdom_pair)（第 1 篇）
40. [sfuncon_pair](#sfuncon_pair)（第 1 篇）
41. [sUs](#sUs)（第 1 篇）
42. [sU{}](#sU%7B%7D)（第 1 篇）
43. [srestr](#srestr)（第 1 篇）
44. [sdom_restr](#sdom_restr)（第 1 篇）
45. [sI{}](#sI%7B%7D)（第 1 篇）
46. [sisrel_restr](#sisrel_restr)（第 1 篇）
47. [soneval_restr](#soneval_restr)（第 1 篇）
48. [simage](#simage)（第 1 篇）
49. [sisrel_torel=](#sisrel_torel%3D)（第 1 篇）
50. [storel_Pr1](#storel_Pr1)（第 1 篇）
51. [sapply](#sapply)（第 1 篇）
52. [sapply_pair@](#sapply_pair%40)（第 1 篇）
53. [srange](#srange)（第 1 篇）
54. [sPr2](#sPr2)（第 1 篇）
55. [s{|@}cn](#s%7B%7C%40%7Dcn)（第 1 篇）
56. [srange{|@}](#srange%7B%7C%40%7D)（第 1 篇）
57. [s\{}](#s%5C%7B%7D)（第 1 篇）
58. [sapply_pair](#sapply_pair)（第 1 篇）
59. [s=<](#s%3D%3C)（第 1 篇）
60. [s={}](#s%3D%7B%7D)（第 1 篇）
61. [schoice](#schoice)（第 1 篇）
62. [ssucc_ord](#ssucc_ord)（第 1 篇）
63. [sisfuncU](#sisfuncU)（第 1 篇）
64. [sdomU](#sdomU)（第 1 篇）
65. [sapplyU1](#sapplyU1)（第 1 篇）
66. [sIs](#sIs)（第 1 篇）
67. [sord@I](#sord%40I)（第 1 篇）
68. [s<S](#s%3CS)（第 1 篇）
69. [strans@t](#strans%40t)（第 1 篇）
70. sapply_restr（第 2 篇）
71. s{|@}=（第 2 篇）
72. sIi（第 2 篇）
73. sn@self（第 2 篇）
74. sfunconS（第 2 篇）
75. sIS（第 2 篇）
76. senumE_succ（第 2 篇）
77. s<I（第 2 篇）
78. stransI（第 2 篇）
79. sordI（第 2 篇）
80. s<I<>（第 2 篇）
81. sord<@|=（第 2 篇）
82. sordtri（第 2 篇）
83. sordind_on（第 2 篇）
84. s=r()（第 2 篇）
85. sfnext（第 2 篇）
86. senum=（第 2 篇）
87. sarepl@（第 2 篇）
88. s@n=（第 2 篇）
89. sord@<&~=（第 2 篇）
90. s{.}<（第 2 篇）
91. sord@S<>（第 2 篇）
92. senum_apply=（第 2 篇）
93. sdomUnion{|@}（第 2 篇）
94. slim_ord（第 2 篇）
95. ssuccS（第 2 篇）
96. slimS@（第 2 篇）
97. slim_UnionS（第 2 篇）
98. s<Union（第 2 篇）
99. sapplyU2（第 2 篇）
100. senumE_lim（第 3 篇）
101. sord_tri（第 3 篇）
102. senumE!（第 3 篇）
103. senumeration（第 3 篇）
104. stransUnion（第 3 篇）
105. sEmp2（第 3 篇）
106. sordUnion（第 3 篇）
107. sordnEOrd（第 3 篇）
108. storel_Pr2（第 3 篇）
109. sord_min（第 3 篇）
110. senum_stop（第 3 篇）
111. srange<>（第 3 篇）
112. srelinv（第 3 篇）
113. s()=（第 3 篇）
114. srelinv@（第 3 篇）
115. sbiject（第 3 篇）
116. s<>rE!（第 3 篇）
117. sE!cn（第 3 篇）
118. sE!cn<>（第 3 篇）
119. sEquiv（第 3 篇）
120. sbiject_Equiv（第 4 篇）
121. sordEquiv（第 4 篇）
122. sXi（第 4 篇）
123. s<t（第 4 篇）
124. sOrder（第 4 篇）
125. sWellOrder（第 4 篇）
126. s{@|}cn（第 4 篇）
127. sord_Well（第 4 篇）
128. sdom<>（第 4 篇）
129. sXe（第 4 篇）
130. s()<>pr（第 4 篇）
131. sX（第 4 篇）
132. sEquiv_biject（第 4 篇）
133. sEquiv_Well（第 5 篇）
134. sWell_all（第 5 篇）


## 定义

<a id="dvoneval"></a>
- D1. dvoneval:(∀r:(oneval(r)↔(∀a:(∀b1:(∀b2:(Rel(a,r,b1)→(Rel(a,r,b2)→(b1=b2))))))))
  用元规则 `mprd`（定义谓词） 定义， 会直接生成定理 `dvoneval`：
  <details>
  <summary><b>定义过程</b></summary>

  ```
  mprd oneval r (Va:(Vb1:(Vb2:(Rel(a,r,b1)>(Rel(a,r,b2)>(b1=b2))))))
  ```
  </details>

<a id="dvispair"></a>
- D2. dvispair:(∀c:(ispair(c)↔(∃x:(∃y:(c=(x,y))))))
  用元规则 `mprd`（定义谓词） 定义， 会直接生成定理 `dvispair`：
  <details>
  <summary><b>定义过程</b></summary>

  ```
  mprd ispair c (Ex:(Ey:(c=(x,y))))
  ```
  </details>

<a id="dvisrel"></a>
- D3. dvisrel:(∀r:(isrel(r)↔(∀c:((c∈r)→ispair(c)))))
  用元规则 `mprd`（定义谓词） 定义， 会直接生成定理 `dvisrel`：
  <details>
  <summary><b>定义过程</b></summary>

  ```
  mprd isrel r (Vc:((c@r)>ispair(c)))
  ```
  </details>

<a id="dvisfunc"></a>
- D4. dvisfunc:(∀r:(isfunc(r)↔(isrel(r)∧oneval(r))))
  用元规则 `mprd`（定义谓词） 定义， 会直接生成定理 `dvisfunc`：
  <details>
  <summary><b>定义过程</b></summary>

  ```
  mprd isfunc r isrel(r)&oneval(r)
  ```
  </details>

<a id="dftorel"></a>
- D5. dftorel:(∀r:(∃f:(∀c:((c∈f)↔((c∈r)∧ispair(c))))))→(∀r:(∀c:((c∈torel(r))↔((c∈r)∧ispair(c)))))
  用元规则 `mf`（定义函数） 定义， 会直接生成定理 `dftorel`：
  <details>
  <summary><b>定义过程</b></summary>

  ```
  mf torel r f (Vc:((c@f)<>((c@r)&ispair(c))))
  ```
  </details>

<a id="dfdom"></a>
- D6. dfdom:(∀r:(∃d:(∀x:((x∈d)↔(∃c:((c∈torel(r))∧(Pr1(c)=x)))))))→(∀r:(∀x:((x∈dom(r))↔(∃c:((c∈torel(r))∧(Pr1(c)=x))))))
  用元规则 `mf`（定义函数） 定义， 会直接生成定理 `dfdom`：
  <details>
  <summary><b>定义过程</b></summary>

  ```
  mf dom r d (Vx:((x@d)<>(Ec:((c@torel(r))&(Pr1(c)=x)))))
  ```
  </details>

<a id="dvfuncon"></a>
- D7. dvfuncon:(∀d:(∀r:(funcon(r,d)↔(isfunc(r)∧(dom(r)=d)))))
  用元规则 `mprd`（定义谓词） 定义， 会直接生成定理 `dvfuncon`：
  <details>
  <summary><b>定义过程</b></summary>

  ```
  mprd funcon r,d isfunc(r)&(dom(r)=d)
  ```
  </details>

<a id="dfchoice"></a>
- D8. dfchoice:(∀x:(∃y:(((x={})→(y={}))∧(¬(x={})→(y∈x)))))→(∀x:(((x={})→(choice(x)={}))∧(¬(x={})→(choice(x)∈x))))
  用元规则 `mf`（定义函数） 定义， 会直接生成定理 `dfchoice`：
  <details>
  <summary><b>定义过程</b></summary>

  ```
  mf choice x y ((x={})>(y={}))&(~(x={})>(y@x))
  ```
  </details>

<a id="dfrestr"></a>
- D9. dfrestr:(∀a:(∀r:(∃g:(∀c:((c∈g)↔((c∈torel(r))∧(Pr1(c)∈a)))))))→(∀a:(∀r:(∀c:((c∈restr(r,a))↔((c∈torel(r))∧(Pr1(c)∈a))))))
  用元规则 `mf`（定义函数） 定义， 会直接生成定理 `dfrestr`：
  <details>
  <summary><b>定义过程</b></summary>

  ```
  mf restr r,a g (Vc:((c@g)<>((c@torel(r))&(Pr1(c)@a))))
  ```
  </details>

<a id="dfrange"></a>
- D10. dfrange:(∀r:(∃d:(∀x:((x∈d)↔(∃c:((c∈torel(r))∧(Pr2(c)=x)))))))→(∀r:(∀x:((x∈range(r))↔(∃c:((c∈torel(r))∧(Pr2(c)=x))))))
  用元规则 `mf`（定义函数） 定义， 会直接生成定理 `dfrange`：
  <details>
  <summary><b>定义过程</b></summary>

  ```
  mf range r d (Vx:((x@d)<>(Ec:((c@torel(r))&(Pr2(c)=x)))))
  ```
  </details>

<a id="dfimage"></a>
- D11. dfimage:(∀a:(∀r:(∃d:(d=range(restr(r,a))))))→(∀a:(∀r:(image(r,a)=range(restr(r,a)))))
  用元规则 `mf`（定义函数） 定义， 会直接生成定理 `dfimage`：
  <details>
  <summary><b>定义过程</b></summary>

  ```
  mf image r,a d d=range(restr(r,a))
  ```
  </details>

<a id="dfapply"></a>
- D12. dfapply:(∀x:(∀r:(∃y:((x∈dom(r))→Rel(x,r,y)))))→(∀x:(∀r:((x∈dom(r))→Rel(x,r,apply(r,x)))))
  用元规则 `mf`（定义函数） 定义， 会直接生成定理 `dfapply`：
  <details>
  <summary><b>定义过程</b></summary>

  ```
  mf apply r,x y (x@dom(r))>Rel(x,r,y)
  ```
  </details>

<a id="dvenum"></a>
- D13. dvenum:(VA:(∀x:(∀f:(enum(f,x,A)↔(funcon(f,S(x))∧(∀z:((z∈S(x))→((((A\image(f,z))={})→(apply(f,z)=A))∧(¬((A\image(f,z))={})→(apply(f,z)=choice(A\image(f,z))))))))))))
  用元规则 `mprd`（定义谓词） 定义， 会直接生成定理 `dvenum`：
  <details>
  <summary><b>定义过程</b></summary>

  ```
  mprd enum f,x,A funcon(f,S(x))&(Vz:((z@S(x))>((((A\image(f,z))={})>(apply(f,z)=A))&(~((A\image(f,z))={})>(apply(f,z)=choice(A\image(f,z)))))))
  ```
  </details>

<a id="dvtrans"></a>
- D14. dvtrans:(∀a:(trans(a)↔(∀x:((x∈a)→(x<a)))))
  用元规则 `mprd`（定义谓词） 定义， 会直接生成定理 `dvtrans`：
  <details>
  <summary><b>定义过程</b></summary>

  ```
  mprd trans a (Vx:((x@a)>(x<a)))
  ```
  </details>

<a id="dvord"></a>
- D15. dvord:(Vα:(ord(α)↔(trans(α)∧(∀x:(∀y:(((x∈α)∧(y∈α))→(((x∈y)|(y∈x))|(x=y))))))))
  用元规则 `mprd`（定义谓词） 定义， 会直接生成定理 `dvord`：
  <details>
  <summary><b>定义过程</b></summary>

  ```
  mprd ord α trans(α)&(Vx:(Vy:(((x@α)&(y@α))>(((x@y)|(y@x))|(x=y)))))
  ```
  </details>

<a id="dfenumeration"></a>
- D16. dfenumeration:(Vλ:(VA:(∃f:(ord(λ)→enum(f,λ,A)))))→(Vλ:(VA:(ord(λ)→enum(enumeration(A,λ),λ,A))))
  用元规则 `mf`（定义函数） 定义， 会直接生成定理 `dfenumeration`：
  <details>
  <summary><b>定义过程</b></summary>

  ```
  mf enumeration A,λ f ord(λ)>enum(f,λ,A)
  ```
  </details>

<a id="dfrelinv"></a>
- D17. dfrelinv:(∀r:(∃f:(f={(Pr2(c),Pr1(c))|c∈torel(r)})))→(∀r:(relinv(r)={(Pr2(c),Pr1(c))|c∈torel(r)}))
  用元规则 `mf`（定义函数） 定义， 会直接生成定理 `dfrelinv`：
  <details>
  <summary><b>定义过程</b></summary>

  ```
  mf relinv r f f={(Pr2(c),Pr1(c))|c@torel(r)}
  ```
  </details>

<a id="dvbiject"></a>
- D18. dvbiject:(∀b:(∀a:(∀f:(biject(f,a,b)↔((funcon(f,a)∧(range(f)=b))∧oneval(relinv(f)))))))
  用元规则 `mprd`（定义谓词） 定义， 会直接生成定理 `dvbiject`：
  <details>
  <summary><b>定义过程</b></summary>

  ```
  mprd biject f,a,b (funcon(f,a)&(range(f)=b))&oneval(relinv(f))
  ```
  </details>

<a id="dford_min"></a>
- D19. dford_min:(VA:(∃y:((¬(A={})∧(Vα:((α∈A)→ord(α))))→((y∈A)∧(Vβ:((β∈A)→(y<β)))))))→(VA:((¬(A={})∧(Vα:((α∈A)→ord(α))))→((ord_min(A)∈A)∧(Vβ:((β∈A)→(ord_min(A)<β))))))
  用元规则 `mf`（定义函数） 定义， 会直接生成定理 `dford_min`：
  <details>
  <summary><b>定义过程</b></summary>

  ```
  mf ord_min A y (~(A={})&(Vα:((α@A)>ord(α))))>((y@A)&(Vβ:((β@A)>(y<β))))
  ```
  </details>

<a id="dvsucc_ord"></a>
- D20. dvsucc_ord:(Vα:(succ_ord(α)↔(Eβ:((β∈α)∧(α=S(β))))))
  用元规则 `mprd`（定义谓词） 定义， 会直接生成定理 `dvsucc_ord`：
  <details>
  <summary><b>定义过程</b></summary>

  ```
  mprd succ_ord α (Eβ:((β@α)&(α=S(β))))
  ```
  </details>

<a id="dvlim_ord"></a>
- D21. dvlim_ord:(Vα:(lim_ord(α)↔((ord(α)∧¬(α={}))∧¬succ_ord(α))))
  用元规则 `mprd`（定义谓词） 定义， 会直接生成定理 `dvlim_ord`：
  <details>
  <summary><b>定义过程</b></summary>

  ```
  mprd lim_ord α (ord(α)&~(α={}))&~succ_ord(α)
  ```
  </details>

## 证明（按依赖顺序）

<a id="s&mp"></a>
- 1. s&mp:\$a2∧\$b2
  条件: \$a1→\$a2 , \$b1→\$b2 , \$a1∧\$b1
  <details>
  <summary><b>证明过程</b></summary>

  ```
  hyp $a1>$a2
  hyp $b1>$b2
  hyp $a1&$b1
  d c:ca1,.cs ~$a1 ~$a2 ~$b1 ~$b2
  d ccc.i ~$a1 ~$a2 ~$b1 ~$b2
  d cccc.&n1 -2 $b2
  d :c:ca1,.cs,.cs ~$a1 ~$a2 ~$b1 ~$b2
  d cca1 ~$a1 ~$a2 ~$b1 ~$b2
  d cccc.&n1 -2 $b1
  d cccc.>FU -1 $a2&$b2
  d cccc<a1 -1 $b1>$b2
  d cccc<a1 -1 $a1>$a2
  d c:ca1,.cs $a1 ~$a2 ~$b1 ~$b2
  d ccc.i $a1 ~$a2 ~$b1 ~$b2
  d cccc.&n1 -2 $b2
  d :c:ca1,.cs,.cs $a1 ~$a2 ~$b1 ~$b2
  d cca1 $a1 ~$a2 ~$b1 ~$b2
  d cccc.&n2 -1 $a1
  d cccc.>FU -1 $a2&$b2
  d cccc<a1 -1 $b1>$b2
  d cccc<a1 -1 $a1>$a2
  d c:ca1,.cs ~$a1 $a2 ~$b1 ~$b2
  d ccc.i ~$a1 $a2 ~$b1 ~$b2
  d cccc.&n2 -1 $a2
  d :c:ca1,.cs,.cs ~$a1 $a2 ~$b1 ~$b2
  d cca1 ~$a1 $a2 ~$b1 ~$b2
  d cccc.&n1 -2 $b1
  d cccc.>FU -1 $a2&$b2
  d cccc<a1 -1 $b1>$b2
  d cccc<a1 -1 $a1>$a2
  d c:ca1,.cs $a1 $a2 ~$b1 ~$b2
  d ccc.i $a1 $a2 ~$b1 ~$b2
  d cccc.&n2 -1 $a2
  d :c:ca1,.cs,.cs $a1 $a2 ~$b1 ~$b2
  d cca1 $a1 $a2 ~$b1 ~$b2
  d cccc.&n2 -1 $a1
  d cccc.>FU -1 $a2&$b2
  d cccc<a1 -1 $b1>$b2
  d cccc<a1 -1 $a1>$a2
  d c:ca1,.cs ~$a1 ~$a2 $b1 ~$b2
  d ccc.i ~$a1 ~$a2 $b1 ~$b2
  d cccc.&n1 -2 $b2
  d :c:ca1,.cs,.cs ~$a1 ~$a2 $b1 ~$b2
  d cca1 ~$a1 ~$a2 $b1 ~$b2
  d cccc.&n1 -2 $b1
  d cccc.>FU -1 $a2&$b2
  d cccc<a1 -1 $b1>$b2
  d cccc<a1 -1 $a1>$a2
  d c:ca1,.cs $a1 ~$a2 $b1 ~$b2
  d ccc.i $a1 ~$a2 $b1 ~$b2
  d cccc.&n1 -2 $b2
  d :c:ca1,.cs,.cs $a1 ~$a2 $b1 ~$b2
  d cca1 $a1 ~$a2 $b1 ~$b2
  d cccc.& -2 -1
  d cccc.>TF -1 -4
  d ccc.i $a1 ~$a2 $b1 ~$b2
  d cca1 $a1 ~$a2 $b1 ~$b2
  d cccc.>TF -1 -2
  d cccc.>FU -1 ($a1&$b1)>($a2&$b2)
  d cccc<a1 -1 $a1>$a2
  d c:ca1,.cs ~$a1 $a2 $b1 ~$b2
  d ccc.i ~$a1 $a2 $b1 ~$b2
  d cccc.&n2 -1 $a2
  d :c:ca1,.cs,.cs ~$a1 $a2 $b1 ~$b2
  d cca1 ~$a1 $a2 $b1 ~$b2
  d cccc.&n1 -2 $b1
  d cccc.>FU -1 $a2&$b2
  d cccc<a1 -1 $b1>$b2
  d cccc<a1 -1 $a1>$a2
  d c:ca1,.cs $a1 $a2 $b1 ~$b2
  d ccc.i $a1 $a2 $b1 ~$b2
  d cccc.&n2 -1 $a2
  d :c:ca1,.cs,.cs $a1 $a2 $b1 ~$b2
  d cca1 $a1 $a2 $b1 ~$b2
  d cccc.& -2 -1
  d cccc.>TF -1 -4
  d ccc.i $a1 $a2 $b1 ~$b2
  d cca1 $a1 $a2 $b1 ~$b2
  d cccc.>TF -1 -2
  d cccc.>FU -1 ($a1&$b1)>($a2&$b2)
  d cccc<a1 -1 $a1>$a2
  d c:ca1,.cs ~$a1 ~$a2 ~$b1 $b2
  d ccc.i ~$a1 ~$a2 ~$b1 $b2
  d cccc.&n1 -2 $b2
  d :c:ca1,.cs,.cs ~$a1 ~$a2 ~$b1 $b2
  d cca1 ~$a1 ~$a2 ~$b1 $b2
  d cccc.&n1 -2 $b1
  d cccc.>FU -1 $a2&$b2
  d cccc<a1 -1 $b1>$b2
  d cccc<a1 -1 $a1>$a2
  d c:ca1,.cs $a1 ~$a2 ~$b1 $b2
  d ccc.i $a1 ~$a2 ~$b1 $b2
  d cccc.&n1 -2 $b2
  d :c:ca1,.cs,.cs $a1 ~$a2 ~$b1 $b2
  d cca1 $a1 ~$a2 ~$b1 $b2
  d cccc.&n2 -1 $a1
  d cccc.>FU -1 $a2&$b2
  d cccc<a1 -1 $b1>$b2
  d cccc<a1 -1 $a1>$a2
  d c:ca1,.cs ~$a1 $a2 ~$b1 $b2
  d ccc.i ~$a1 $a2 ~$b1 $b2
  d cccc.& -2 -1
  d cccc<a1 -1 $a1&$b1
  d cccc<a1 -1 $b1>$b2
  d cccc<a1 -1 $a1>$a2
  d c:ca1,.cs $a1 $a2 ~$b1 $b2
  d ccc.i $a1 $a2 ~$b1 $b2
  d cccc.& -2 -1
  d cccc<a1 -1 $a1&$b1
  d cccc<a1 -1 $b1>$b2
  d cccc<a1 -1 $a1>$a2
  d c:ca1,.cs ~$a1 ~$a2 $b1 $b2
  d ccc.i ~$a1 ~$a2 $b1 $b2
  d cccc.&n1 -2 $b2
  d :c:ca1,.cs,.cs ~$a1 ~$a2 $b1 $b2
  d cca1 ~$a1 ~$a2 $b1 $b2
  d cccc.&n1 -2 $b1
  d cccc.>FU -1 $a2&$b2
  d cccc<a1 -1 $b1>$b2
  d cccc<a1 -1 $a1>$a2
  d c:ca1,.cs $a1 ~$a2 $b1 $b2
  d ccc.i $a1 ~$a2 $b1 $b2
  d cccc.&n1 -2 $b2
  d :c:ca1,.cs,.cs $a1 ~$a2 $b1 $b2
  d cca1 $a1 ~$a2 $b1 $b2
  d cccc.& -2 -1
  d cccc.>TF -1 -4
  d ccc.i $a1 ~$a2 $b1 $b2
  d cccc<a1 -1 $b1
  d cccc.>TF -1 -3
  d c:ca1,.cs $a1 ~$a2 $b1 $b2
  d :c:ca1,.cs,.cs $a1 ~$a2 $b1 $b2
  d cccc.>TF -1 -2
  d cccc.>FU -1 ($b1>$b2)>(($a1&$b1)>($a2&$b2))
  d c:ca1,.cs ~$a1 $a2 $b1 $b2
  d ccc.i ~$a1 $a2 $b1 $b2
  d cccc.& -2 -1
  d cccc<a1 -1 $a1&$b1
  d cccc<a1 -1 $b1>$b2
  d cccc<a1 -1 $a1>$a2
  d c:ca1,.cs $a1 $a2 $b1 $b2
  d ccc.i $a1 $a2 $b1 $b2
  d cccc.& -2 -1
  d cccc<a1 -1 $a1&$b1
  d cccc<a1 -1 $b1>$b2
  d cccc<a1 -1 $a1>$a2
  d ccc.m2 -57 -135
  d ccc.m2 -49 -127
  d ccc.m2 -44 -119
  d ccc.m2 -39 -111
  d ccc.m2 -31 -103
  d ccc.m2 -18 -92
  d ccc.m2 -13 -84
  d ccc.m2 -8 -73
  d cc.m2 -4 -8
  d cc.m2 -4 -8
  d cc.m2 -4 -8
  d cc.m2 -4 -8
  d c.m2 -2 -4
  d c.m2 -2 -4
  d .m2 -1 -2
  d mp -1 0
  d mp -1 1
  d mp -1 2
  m s&mp
  ```
  </details>

<a id="strans"></a>
- 2. strans:trans(#nf(\$a,\$x))↔(∀\$x:((\$x∈#nf(\$a,\$x))→(\$x<#nf(\$a,\$x))))
  <details>
  <summary><b>证明过程</b></summary>

  ```
  d dvtrans
  d u<a4 -1 # #
  d v:#:.Vcn<>,.<>t -1 #x
  d v:#:.Vcn<>,.<>t -1 $x
  d <a4 -1 #nf($a,$x)
  m strans
  ```
  </details>

<a id="sord"></a>
- 3. sord:ord(#nf(\$α,\$x,\$y))↔(trans(#nf(\$α,\$x,\$y))∧(∀#nf(\$x,\$y):(∀\$y:(((#nf(\$x,\$y)∈#nf(\$α,\$x,\$y))∧(\$y∈#nf(\$α,\$x,\$y)))→(((#nf(\$x,\$y)∈\$y)|(\$y∈#nf(\$x,\$y)))|(#nf(\$x,\$y)=\$y))))))
  <details>
  <summary><b>证明过程</b></summary>

  ```
  d dvord
  d v:#::.<>i:.Vcn<>,.<>r&,.<>t -1 #x
  d v:#::.<>i::v.Vcn<>,.<>rV,.<>r&,.<>t -1 #y
  d u<a4 -1 # #
  d v:#::.<>i::v.Vcn<>,.<>rV,.<>r&,.<>t -1 $y
  d v:#::.<>i:.Vcn<>,.<>r&,.<>t -1 #nf($x,$y)
  d <a4 -1 #nf($α,$x,$y)
  m sord
  ```
  </details>

<a id="s=r&lt;"></a>
- 4. s=r<:(\$a1<\$b1)↔(\$a2<\$b2)
  条件: \$a1=\$a2 , \$b1=\$b2
  <details>
  <summary><b>证明过程</b></summary>

  ```
  hyp $a1=$a2
  hyp $b1=$b2
  d <a8 0 $a1<$b1 1
  d <a8 1 $a2<$b1 -1
  d .t -2 -1
  d .=s 0
  d .=s 1
  d <a8 -2 $a2<$b2 1
  d <a8 -2 $a1<$b2 -1
  d .t -2 -1
  d .<> -6 -1
  m s=r<
  ```
  </details>

<a id="s&lt;U"></a>
- 5. s<U:(\$x<\$y)→(\$x<(\$yU\$z))
  <details>
  <summary><b>证明过程</b></summary>

  ```
  d vvv.i x y z x<y
  d vvvc:d<,<<.<>1 -1 a
  d vvvcvc:dU:.|1,<<.<>2 -1 z
  d vvvc:d<,<<.<>2 -1
  d vu<a4 -1 #y #y
  d u<a4 -1 #x #x
  d vv<a4 -1 $z
  d v<a4 -1 $y
  d <a4 -1 $x
  m s<U
  ```
  </details>

<a id="s&lt;i"></a>
- 6. s<i:\$0<\$0
  <details>
  <summary><b>证明过程</b></summary>

  ```
  d d< $0 ##x $0
  d v.i ##x ##x@$0
  d <<.<>2 -2 -1
  m s<i
  ```
  </details>

<a id="stransS"></a>
- 7. stransS:trans(\$α)→trans(S(\$α))
  <details>
  <summary><b>证明过程</b></summary>

  ```
  d v.i α trans(α)
  d vc<a6 -1 x
  d vcv<a1 -1 x@α
  d vv.i α x x@α
  d v<a1 -1 trans(α)
  d vcvc<::strans,<<.<>1,.Ve -3 -1
  d vcvc::a7:dS,s=r<:<s<U,<<.<>2 -1
  d vcv<a1 -1 x@S(α)
  d vv.i α x x=α
  d vvc::#:a7,s=r<:::a7:dS,s=r<::s<i,<s<U,<<.<>2,<<.<>2 -1
  d vv<a1 -1 x@S(α)
  d v<a1 -1 trans(α)
  d vv.i α x x@S(α)
  d vvc:dU:::a7:dS,.=r@,<<.<>1,<<.<>1 -1
  d vvc:d|:::d|,<<.<>1::d{.},<.<>1,.t,<<.<>2 -1
  d v<a1 -1 trans(α)
  d vcvc<.|m -9 -5 -1
  d vc:strans,<<.<>2 -1
  d <a4 -1 $α
  m stransS
  ```
  </details>

<a id="sordS"></a>
- 8. sordS:ord(\$α)→ord(S(\$α))
  <details>
  <summary><b>证明过程</b></summary>

  ```
  d v.i α ord(α)
  d vc:sord,<<.<>1 -1 x y
  d vc:.&1,<stransS -1
  d vc::.&2,<a6,<a6 -2 x y
  d vcvv::.Ve,.Ve,.&m1 -1
  d vcvv<a1 -1 (x@S(α))&(y@S(α))
  d vvv:>>::::a7,.=r@,<<.<>2,.|1,.|1,.cs α x y x α y y@x x=y
  d vvv<a1 -1 (x@S(α))&(y@S(α))
  d v<a1 -1 ord(α)
  d vvv.i α x y (x@S(α))&(y@S(α))
  d vvvc:d|:::d|::::a7:dS,.=r@:dU,.<>t:.&2,<<.<>1,<<.<>1::d{.},<.<>1,.t,<<.<>2 -1
  d v<a1 -1 ord(α)
  d vcvvc:#:#:<a1,c<.|m -7 -4 -1
  d vvv>>::<::a7,.=r@,<.<>2,.|2,.|1 α x y x α y x@y x=y
  d vvv<a1 -1 (x@S(α))&(y@S(α))
  d vvv>>::#:.=s,.=t,.|2 α x y x α y (x@y)|(y@x)
  d vvv<a1 -1 (x@S(α))&(y@S(α))
  d vvvc:#:#:<a1,c<.|m -3 -1 -7
  d v<a1 -1 ord(α)
  d vvvc:d|:::d|::::a7:dS,.=r@:dU,.<>t:.&1,<<.<>1,<<.<>1::d{.},<.<>1,.t,<<.<>2 -10
  d v<a1 -1 ord(α)
  d vcvvc<.|m -9 -3 -1
  d vc:sord:.&,<<.<>2 -20 -1
  d <a4 -1 $α
  m sordS
  ```
  </details>

<a id="s{..}2"></a>
- 9. s{..}2:\$1∈{\$0,\$1}
  <details>
  <summary><b>证明过程</b></summary>

  ```
  d d{..} $1 $0 $1
  d a7 $1
  d .|2 -1 $1=$0
  d <<.<>2 -3 -1
  m s{..}2
  ```
  </details>

<a id="s{..}1"></a>
- 10. s{..}1:\$0∈{\$0,\$1}
  <details>
  <summary><b>证明过程</b></summary>

  ```
  d d{..} $0 $0 $1
  d a7 $0
  d .|1 -1 $0=$1
  d <<.<>2 -3 -1
  m s{..}1
  ```
  </details>

<a id="s=n{}"></a>
- 11. s=n{}:¬(\$b={})
  条件: \$a∈\$b
  <details>
  <summary><b>证明过程</b></summary>

  ```
  hyp $a@$b
  d d{}
  d <a4 -1 $a
  d a8 $b {} $a@$b -1
  d <.cs -1 0
  d <.a30 -1
  d mp -1 -4
  m s=n{}
  ```
  </details>

<a id="sn@@self"></a>
- 12. sn@@self:¬((\$x∈\$y)∧(\$y∈\$x))
  <details>
  <summary><b>证明过程</b></summary>

  ```
  d vv.i x y ~~((x@y)&(y@x))
  d vvc<a6 -1 z
  d vvcv<.ne -1
  d vvcv:dI::.&2:s{..}2,.&,<<.<>2 -1 x
  d vvcv<a1 -1 ((z=x)|(z=y))&((zI{x,y})={})
  d vvv.i x y z ((z=x)|(z=y))&((zI{x,y})={})
  d vvvc.&2 -1
  d vvvc<:a8,.cs -1 z x 0
  d vv<a1 -1 ~~((x@y)&(y@x))
  d vvcvc:<a1,c<<:a8,.cs -5 -1 0
  d vvvd{} x y z
  d vvv<a4 -1 y
  d vvv<a1 -1 ((z=x)|(z=y))&((zI{x,y})={})
  d vv<a1 -1 ~~((x@y)&(y@x))
  d vvcvc:#:<a1,c.m -5 -1 ~((x@y)&(y@x))
  d vvcv:dI::.&1:s{..}1,.&,<<.<>2 -13 y
  d vvcv<a1 -1 ((z=x)|(z=y))&((zI{x,y})={})
  d vvvc<:a8,.cs -11 z y 0
  d vv<a1 -1 ~~((x@y)&(y@x))
  d vvcvc:<a1,c<<:a8,.cs -3 -1 0
  d vvv.Ve -10
  d vvv<a1 -1 ((z=x)|(z=y))&((zI{x,y})={})
  d vv<a1 -1 ~~((x@y)&(y@x))
  d vvcvc:#:<a1,c.m -4 -1 ~((x@y)&(y@x))
  d vvvc.&1 -19
  d vv<a1 -1 ~~((x@y)&(y@x))
  d vvcvc<.|m -12 -3 -1
  d vvvc>.Ecn x y x ~(x={}) y (y@x)&((yIx)={}) z
  d vv.areg x y
  d vvvcmp -2 -1
  d vv<a4 -1 {x,y}
  d vvs{..}1 x y x y
  d vvs=n{} -1
  d vvmp -3 -1
  d vv::v:d{..}:.<>i,.<>r&,.<>rE,<<.<>1 -1
  d vv<a1 -1 ~~((x@y)&(y@x))
  d vvc:.Emp,.Ee -10 -1
  d vv<.mn -1
  d u<a4 -1 # #
  d v<a4 -1 $y
  d <a4 -1 $x
  m sn@@self
  ```
  </details>

<a id="sn@@@self"></a>
- 13. sn@@@self:¬(((\$x∈\$y)∧(\$y∈\$z))∧(\$z∈\$x))
  <details>
  <summary><b>证明过程</b></summary>

  ```
  d vvv.areg x y z
  d vvvvc.Ecn -1 α
  d vvv<a4 -1 {x,y}U{z}
  d vvv:dU:::d{.}:a7,<<.<>2,.|2,<<.<>2 x y z z {x,y}
  d vvvs=n{} -1
  d vvvmp -3 -1
  d vvv<a1 -1 ((x@y)&(y@z))&(z@x)
  d vvv.i x y z ((x@y)&(y@z))&(z@x)
  d vvvc<a6 -1 α
  d vvvcv<a1 -1 (α@({x,y}U{z}))&((αI({x,y}U{z}))={})
  d vvvv.i x y z α (α@({x,y}U{z}))&((αI({x,y}U{z}))={})
  d vvv<a1 -1 ((x@y)&(y@z))&(z@x)
  d vvvcvc<<<<<<<::::::>>>>>>>:::::::dU:.&1,<<.<>1,::.<>i:d{.},.<>r|,<<.<>1,::d{..}:.<>i,.<>r|,<<.<>1,.|a:::<<::>>>::#::::a7,.=r@:.&2,<<.<>2::dU:::d{.}:a7,<<.<>2,.|2,<<.<>2,:dI:.&,<<.<>2,::a7:.&2,.=r@,<<.<>1,:#::d{},<a4,.m,c.cs,.cs,<.a30,<.mn,<:d|,<<.<>1:::<<::>>>::#::::a7,.=r@::.&1,.&1,<<.<>2::dU::s{..}1,.|1,<<.<>2,:dI:.&,<<.<>2,::a7:.&2,.=r@,<<.<>1,:#::d{},<a4,.m,c.cs,.cs,<.a30,<.mn,<:d|,<<.<>1:::<<::>>>::#::::a7,.=r@::.&1,.&2,<<.<>2::dU::s{..}2,.|1,<<.<>2,:dI:.&,<<.<>2,::a7:.&2,.=r@,<<.<>1,:#::d{},<a4,.m,c.cs,.cs,<.a30,<.mn,.m,.cs,cc.cs,cccc.cs,c.cs,ccc.cs,cc.cs -3 -3 -3 -1 -1 -1 -1 ~((α@({x,y}U{z}))&((αI({x,y}U{z}))={}))
  d vvvcv:<.a30,<.mn -1
  d vvvc:#::.nEVn,<<.<>2,.m -8 -1 ~(((x@y)&(y@z))&(z@x))
  d vvv<.a30 -1
  d vvv<.mn -1
  d u<a4 -1 #x #x
  d vu<a4 -1 #y #y
  d vv<a4 -1 $z
  d v<a4 -1 $y
  d <a4 -1 $x
  m sn@@@self
  ```
  </details>

<a id="sord@ord"></a>
- 14. sord@ord:ord(\$α)→((\$β∈\$α)→ord(\$β))
  <details>
  <summary><b>证明过程</b></summary>

  ```
  d vvv.i α β x x@β
  d vvvc<a6 -1 y
  d vvvcv<a1 -1 y@x
  d vvvv.i α β x y y@x
  d vvv<a1 -1 x@β
  d vvvcvc<<:>>::::#:::>:a7,.=r@,c<.<>1,:#:<a1,cmp,:<a1,c.&,c:#:sn@@self,.m,<.a30,<.mn,.cs -3 -1
  d vvvcvc<a1 -1 ~(y@β)
  d vv<a1 -1 β@α
  d vv<a1 -1 ord(α)
  d vvvv.i α β x y ~(y@β)
  d vvvv<a1 -1 y@x
  d vvv<a1 -1 x@β
  d vv<a1 -1 β@α
  d vv<a1 -1 ord(α)
  d vv.i α β ord(α)
  d vvc<a6 -1 x
  d vvcv<a6 -1 y
  d vvcvv:sord,<<.<>1 -1 x y
  d vvcvv:.&2,<a4 -1 β
  d vvcvv<a1 -1 y@x
  d vvcv<a1 -1 x@β
  d vvc<a1 -1 β@α
  d vv.i α β β@α
  d vvc<a6 -1 x
  d vvcv<a6 -1 y
  d vvcvv<a1 -1 y@x
  d vvcv<a1 -1 x@β
  d vv<a1 -1 ord(α)
  d vvcv<a1 -11 x@β
  d vvc<a1 -1 β@α
  d vvc<a1 -13 β@α
  d vv<a1 -7 ord(α)
  d vvccvv<::strans:.&1,<<.<>1,.Ve -2 -1
  d vvccv<a1 -1 x@β
  d vv<a1 -33 β@α
  d vv<a1 -1 ord(α)
  d vvccvcv<::d<,<<.<>1,.Ve -3 -1
  d vvccvcv<::strans:.&1,<<.<>1,.Ve -8 -1
  d vvccvcv<a1 -1 y@x
  d vv<a1 -35 β@α
  d vv<a1 -1 ord(α)
  d vvccvcvc<::d<,<<.<>1,.Ve -3 -1
  d vvccvcvc:.Ve:.&,mp -21 -15 -1
  d vvccvcvc.|a -1
  d vvccvcvc<a1 -1 ~(y@β)
  d vvccvcvcc::.<>i:<:::d|,<.<>1,.cs:c>.|2,c.<>,.<>r|,<<.<>1 -32 -1
  d vvccvcvcc.|s -1
  d vvccvcvcc:<:::d|,<.<>1,.cs:c>.|2,c.<>,<<.<>1 -39 -1
  d vvvvc<a1 -45 ~(y@β)
  d vvv<a1 -1 x@β
  d vv<a1 -1 β@α
  d vv<a1 -1 ord(α)
  d vvvcv<a1 -51 ~(y@β)
  d vvvcv<a1 -1 y@x
  d vv<a1 -1 β@α
  d vv<a1 -1 ord(α)
  d vvccvcvcc::.&,.&:sn@@@self,.m -9 -5 -1 ~(β@y)
  d vvccvcvcc.m -10 -1 ~~(y@β)
  d vvccvcvc<a3 -1
  d vvccvcvc<.mn -1
  d vvccvc:d<,<<.<>2 -1
  d vvcc:strans,<<.<>2 -1
  d vvc:sord,<<.<>1 -48 x y
  d vvc<a1 -1 β@α
  d vv<a1 -42 ord(α)
  d vvcc<::strans:.&1,<<.<>1,.Ve -2 -1
  d vvcc:u:v>.&1::d<,<<.<>1,v.t,.Vs -1 y x y@β
  d vvccu:v>.&2::d<,<<.<>1,v.t -2 x y x@β
  d vvccvvc.& -2 -1
  d vvcc:#:.&2,vv.t -1 -6
  d vvcc:sord:.&,<<.<>2 -9 -1
  d u<a4 -1 # #
  d v<a4 -1 $β
  d <a4 -1 $α
  m sord@ord
  ```
  </details>

<a id="sordind"></a>
- 15. sordind:(Vλ:(ord(λ)→((Vμ:((μ∈λ)→#rp(#nf(\$0,λ,μ),\$1,μ)))→#rp(#nf(\$0,λ,μ),\$1,λ))))→(Vλ:(ord(λ)→#rp(#nf(\$0,λ,μ),\$1,λ)))
  <details>
  <summary><b>证明过程</b></summary>

  ```
  d :.nVEn,<.<>1 λ ord(λ)>#rp(#nf($0,λ,μ),$1,λ)
  d ce:<::.>|,<.<>2,<.a30,.n|& -1
  d ce<:.ne,>:#:.i,s&mp -1
  d vvd{@|} λ μ μ S(λ) ~#rp(#nf($0,λ,μ),$1,μ)
  d v.Erp λ (μ@S(λ))&~#rp(#nf($0,λ,μ),$1,μ) μ λ
  d v:.&m1:::a7:dS,.=r@::dU:::d{.}:a7,<<.<>2,.|2,<<.<>2,<<.<>2,mp -1
  d v:v<.<>2,>.Emp -3
  d vd{} λ
  d vu<a4 -1 μ μ
  d v<:>:.=s,<a8,.cs -1 {μ@S(λ)|~#rp(#nf($0,λ,μ),$1,μ)} {} -1
  d v:<.a30,::dE,<.<>1,.t -1
  d v:.t,.t -6 -5 -1
  d v.areg λ
  d vvvd{} λ x y
  d vvvu<a4 -1 z z
  d vvv<:>:.=s,<a8,.cs -1 yIx {} 0
  d vvvc:.nEVn,<<.<>2 -1
  d vvvvdI λ x y z z y x
  d vvv:#:::v<.<>2,>.Emp,<.a30,.t -2 -1
  d vvvc:.nEVn,<<.<>1 -1
  d vvvcv<::d&,<.<>2,<.a31 -1
  d vv:#::v>:.i,s&mp,>.Emp,.t -9 -1
  d vvv>u<a4 λ x y z (z@y)>~(z@x) # #
  d vv:#::v>:.i,s&mp,>.Emp,.t -2 -1
  d vvc.Ecn -1 μ
  d v<a4 -1 {μ@S(λ)|~#rp(#nf($0,λ,μ),$1,μ)}
  d v.t -15 -1
  d vv<.<>1 -24
  d v:#::v>:#:.i,s&mp,>.Emp,.t -2 -1
  d vu<a4 -26 # #
  d v<a6 -1 μ
  d vvv:<.<>2,<.a30 -1
  d vvvc:<::d&,<.<>2,<.a31,c<.ne -1
  d v>:strans:::sord:<sordS,<<.<>1,.&1,<<.<>1 λ λ μ #1 #2
  d v>::strans:::sord:<sordS,<<.<>1,.&1,<<.<>1,vc:d<,<<.<>1 λ λ # μ #1 #2
  d v:<a1,cv<a1 -3 ord(λ) μ@S(λ)
  d vcvcv::<a1,c.t,.cs -2 -1
  d vcvc:v>cmp,<a5 -1
  d v>u<:sordS:sord@ord,.t λ λ μ μ
  d vcv::c<a1,.&m2,.&m2 -2 ~#rp(#nf($0,λ,μ),$1,μ)
  d vcv:>:.&1,.&2,c.& -1
  d vcv::>:.&1,.&1,.t,c.& -3 -1
  d v:>.&2,.t -14 ord(λ)
  d v>u<a4 λ # (#@λ)>#rp(#nf($0,λ,μ),$1,#) μ μ
  d v:>.&1,.t -3 ~#rp(#nf($0,λ,μ),$1,λ)
  d vc.Emp -1 -3
  d :#:>.Emp,.t -44 -1
  d c.Ee -1
  d c.Ecn -1 λ
  d :#::v:>:.i,s&mp,>:.i,s&mp,>.Emp,.t -1 -6
  d ce<:d&,<.<>1 -1
  d c:.nVEn,<<.<>2 -1
  d <a3 -1
  d :>vc<::d&,<.<>1,<.a32,.t -1
  d :>vc<.a30,.t -1
  m sordind
  ```
  </details>

<a id="sfuncon"></a>
- 16. sfuncon:funcon(\$r,\$d)↔(isfunc(\$r)∧(dom(\$r)=\$d))
  <details>
  <summary><b>证明过程</b></summary>

  ```
  d dvfuncon
  d u<a4 -1 # #
  d v<a4 -1 $r
  d <a4 -1 $d
  m sfuncon
  ```
  </details>

<a id="sisfunc"></a>
- 17. sisfunc:isfunc(\$r)↔(isrel(\$r)∧oneval(\$r))
  <details>
  <summary><b>证明过程</b></summary>

  ```
  d :dvisfunc,<a4 $r
  m sisfunc
  ```
  </details>

<a id="sispair"></a>
- 18. sispair:ispair(#nf(\$c,\$x,\$y))↔(∃#nf(\$x,\$y):(∃\$y:(#nf(\$c,\$x,\$y)=(#nf(\$x,\$y),\$y))))
  <details>
  <summary><b>证明过程</b></summary>

  ```
  d dvispair
  d .Vcn -1 #c
  d v:#:.Ecn<>,.<>t -1 #x
  d v:#::v.Ecn<>,.<>rE,.<>t -1 #y
  d v:#::v.Ecn<>,.<>rE,.<>t -1 $y
  d v:#:.Ecn<>,.<>t -1 #nf($x,$y)
  d <a4 -1 #nf($c,$x,$y)
  m sispair
  ```
  </details>

<a id="sispair_pair"></a>
- 19. sispair_pair:ispair((\$x,\$y))
  <details>
  <summary><b>证明过程</b></summary>

  ```
  d vv.Erp #x #y (Ey:((#x,#y)=(x,y))) x #x
  d vv.Erp #x #y (#x,#y)=(#x,y) y #y
  d vv::#::#:a7,mp,mp,:sispair,<<.<>2 -2 -1
  d v<a4 -1 $y
  d <a4 -1 $x
  m sispair_pair
  ```
  </details>

<a id="sisrel"></a>
- 20. sisrel:isrel(#nf(\$r,\$c))↔(∀\$c:((\$c∈#nf(\$r,\$c))→ispair(\$c)))
  <details>
  <summary><b>证明过程</b></summary>

  ```
  d dvisrel
  d u<a4 -1 # #
  d v:#:.Vcn<>,.<>t -1 #c
  d v:#:.Vcn<>,.<>t -1 $c
  d <a4 -1 #nf($r,$c)
  m sisrel
  ```
  </details>

<a id="sisrel_pair"></a>
- 21. sisrel_pair:isrel({(\$x,\$y)})
  <details>
  <summary><b>证明过程</b></summary>

  ```
  d vvv>:::d{.},<<.<>1,.=s:sispair_pair,<<a8 #x #y c c (#x,#y) #x #y 0
  d vv:sisrel,<<.<>2 -1
  d v<a4 -1 $y
  d <a4 -1 $x
  m sisrel_pair
  ```
  </details>

<a id="s{.}=e"></a>
- 22. s{.}=e:({\$1}={\$2})↔(\$1=\$2)
  <details>
  <summary><b>证明过程</b></summary>

  ```
  d vd{.} ## ## $1
  d vd{.} ## ## $2
  d a8 {$1} {$2} (V##:((##@{$1})<>(##=$1))) 0
  d .cs -1
  d mp -1 -4
  d v.<>s -4
  d <a1 -1 {$1}={$2}
  d cv.<>t -1 -3
  d v.<>1 ## ##=$2 ##=$1
  d <a5 -1
  d .t -3 -1
  d va8 ## ## $2 ##=$1 0
  d <a1 -1 {$1}={$2}
  d cvcmp -1 -3
  d c<a4 -1 $2
  d .cs -1
  d a7 $2
  d mp -2 -1
  d >.=s $2 $1
  d .t -2 -1
  d a8 $1 $2 {$1}={$1} -1
  d .cs -1
  d a7 {$1}
  d mp -2 -1
  d .<> -5 -1
  m s{.}=e
  ```
  </details>

<a id="s{.=..}"></a>
- 23. s{.=..}:(\$a=\$b)∧(\$a=\$c)
  条件: {\$a}={\$b,\$c}
  <details>
  <summary><b>证明过程</b></summary>

  ```
  hyp {$a}={$b,$c}
  d d{.} $b $a
  d d{.} $c $a
  d s{..}1 $b $c
  d s{..}2 $c $b
  d .=s 0
  d <<a8 -1 -3 1
  d <<a8 -2 -3 1
  d <<.<>1 -7 -2
  d <<.<>1 -7 -2
  d .=s -2
  d .=s -2
  d .& -2 -1
  m s{.=..}
  ```
  </details>

<a id="s()1"></a>
- 24. s()1:\$a1=\$a2
  条件: (\$a1,\$b1)=(\$a2,\$b2)
  <details>
  <summary><b>证明过程</b></summary>

  ```
  hyp ($a1,$b1)=($a2,$b2)
  d d() $a1 $b1
  d d() $a2 $b2
  d .=s -2
  d .=t -1 0
  d .=t -1 -3
  d s{..}1 {$a1} {$a1,$b1}
  d <<a8 -2 -1 1
  d d{..} {$a1} {$a2} {$a2,$b2}
  d <<.<>1 -1 -2
  d s{.}=e $a1 $a2
  d .<>i {$a1}={$a2,$b2}
  d .<>r| -2 -1
  d <<.<>1 -1 -4
  d d| $a1=$a2 {$a1}={$a2,$b2}
  d <<.<>1 -1 -2
  d >s{.=..} $a1 $a2 $b2
  d >.&1 $a1=$a2 $a1=$b2
  d .t -2 -1
  d .t -4 -1
  d <.mn -1
  m s()1
  ```
  </details>

<a id="s{..}s"></a>
- 25. s{..}s:{\$0,\$1}={\$1,\$0}
  <details>
  <summary><b>证明过程</b></summary>

  ```
  d vd{..} ##x ##x $0 $1
  d vd{..} ##x ##x $1 $0
  d v>.|s ##x ##x=$0 ##x=$1
  d v>.|s ##x ##x=$1 ##x=$0
  d v.<> -2 -1
  d v.<>t -5 -1
  d v.<>s -5
  d v.<>t -2 -1
  d .aext
  d .Vcn -1 ##xx
  d v.Vcn -1 ##yy
  d vv>.Vcn ##xx ##yy ##x (##x@##xx)<>(##x@##yy) z
  d vv.t -1 -2
  d <a4 -1 {$0,$1}
  d <a4 -1 {$1,$0}
  d mp -1 -8
  m s{..}s
  ```
  </details>

<a id="s{..}i"></a>
- 26. s{..}i:{\$0}={\$0,\$0}
  <details>
  <summary><b>证明过程</b></summary>

  ```
  d vd{.} ## ## $0
  d vd{..} ## ## $0 $0
  d v>.|i ## ##=$0
  d v>.|1 ## ##=$0 ##=$0
  d v.<> -1 -2
  d v.<>t -5 -1
  d v.<>s -5
  d v.<>t -2 -1
  d .aext
  d .Vcn -1 ##x
  d v.Vcn -1 ##y
  d vv>.Vcn ##x ##y ## (##@##x)<>(##@##y) z
  d vv.t -1 -2
  d <a4 -1 {$0}
  d <a4 -1 {$0,$0}
  d mp -1 -8
  m s{..}i
  ```
  </details>

<a id="s{..}t"></a>
- 27. s{..}t:\$a=\$c
  条件: {\$a,\$b}={\$b,\$c}
  <details>
  <summary><b>证明过程</b></summary>

  ```
  hyp {$a,$b}={$b,$c}
  d a8 $a $b {$a,$b}={$a,$b} 1
  d .cs -1
  d a7 {$a,$b}
  d mp -2 -1
  d s{..}i $b
  d <a1 -1 $a=$b
  d c.=t -1 -3
  d <a1 0 $a=$b
  d c.=t -2 -1
  d cs{.=..} -1
  d >.&2 $b=$b $b=$c
  d .t -2 -1
  d .i $a=$b
  d c.=t -1 -2
  d s{..}1 $a $b
  d <<a8 0 -1 0
  d d{..} $a $b $c
  d <<.<>1 -1 -2
  d d| $a=$b $a=$c
  d <<.<>1 -1 -2
  d .m2 -7 -1
  m s{..}t
  ```
  </details>

<a id="s()2"></a>
- 28. s()2:\$b1=\$b2
  条件: (\$a1,\$b1)=(\$a2,\$b2)
  <details>
  <summary><b>证明过程</b></summary>

  ```
  hyp ($a1,$b1)=($a2,$b2)
  d s()1 0
  d d() $a1 $b1
  d d() $a2 $b2
  d .=s -2
  d .=t -1 0
  d .=t -1 -3
  d <<a8 -6 -1 1
  d s{..}s {$a2} {$a2,$b2}
  d .=t -2 -1
  d .=s -1
  d s{..}t -1
  d .=s -11
  d <<a8 -1 -2 1
  d s{..}s $b2 $a1
  d .=t -1 -2
  d s{..}t -1
  d .=s -1
  m s()2
  ```
  </details>

<a id="sE="></a>
- 29. sE=:(∃\$x:((\$x=#nf(\$1,\$x))∧\$2))↔#rp(\$2,\$x,#nf(\$1,\$x))
  <details>
  <summary><b>证明过程</b></summary>

  ```
  d v.i $x ($x=#nf($1,$x))&$2
  d vc.&1 -1
  d vc.&2 -2
  d vc<<a8 -2 -1 0
  d <a1 -1 (E$x:(($x=#nf($1,$x))&$2))
  d .i (E$x:(($x=#nf($1,$x))&$2))
  d c.Emp -2 -1
  d c.Ee -1
  d .i #rp($2,$x,#nf($1,$x))
  d ca7 #rp($2,$x,#nf($1,$x)) #nf($1,$x)
  d c.& -1 -2
  d c.Erp #rp($2,$x,#nf($1,$x)) ($x=#nf($1,$x))&$2 $x #nf($1,$x)
  d cmp -1 -2
  d .<> -6 -1
  m sE=
  ```
  </details>

<a id="sRel"></a>
- 30. sRel:Rel(\$a,\$r,\$b)↔((\$a,\$b)∈\$r)
  <details>
  <summary><b>证明过程</b></summary>

  ```
  d dRel
  d vvvsE= a b r f (a,b) f@r
  d vvv:v:>.&s,:>.&s,.<>,.<>rE a b r f f@r f=(a,b)
  d vvv.<>t -3 -1
  d vvv.<>t -1 -3
  d vv.Vcn -1 #r
  d v.Vcn -1 #b
  d <a4 -1 $a
  d <a4 -1 $b
  d <a4 -1 $r
  m sRel
  ```
  </details>

<a id="soneval"></a>
- 31. soneval:oneval(#nf(\$r,\$a,\$b1,\$b2))↔(∀#nf(\$a,\$b1,\$b2):(∀#nf(\$b1,\$b2):(∀\$b2:(((#nf(\$a,\$b1,\$b2),#nf(\$b1,\$b2))∈#nf(\$r,\$a,\$b1,\$b2))→(((#nf(\$a,\$b1,\$b2),\$b2)∈#nf(\$r,\$a,\$b1,\$b2))→(#nf(\$b1,\$b2)=\$b2))))))
  <details>
  <summary><b>证明过程</b></summary>

  ```
  d dvoneval
  d u<a4 -1 #r #r
  d v:#:.Vcn<>,.<>t -1 #a
  d v:#::v.Vcn<>,.<>rV,.<>t -1 #b1
  d v:#::v:v.Vcn<>,.<>rV,.<>rV,.<>t -1 #b2
  d v:#::v:v.Vcn<>,.<>rV,.<>rV,.<>t -1 $b2
  d v:#::v.Vcn<>,.<>rV,.<>t -1 #nf($b1,$b2)
  d v:#:.Vcn<>,.<>t -1 #nf($a,$b1,$b2)
  d <a4 -1 #nf($r,$a,$b1,$b2)
  d .<>i oneval(#nf($r,$a,$b1,$b2))
  d vvvsRel #nf($a,$b1,$b2) #nf($b1,$b2) $b2 #nf($a,$b1,$b2) #nf($r,$a,$b1,$b2) #nf($b1,$b2)
  d vvvsRel #nf($a,$b1,$b2) #nf($b1,$b2) $b2 #nf($a,$b1,$b2) #nf($r,$a,$b1,$b2) $b2
  d vvv.<>i #nf($a,$b1,$b2) #nf($b1,$b2) $b2 #nf($b1,$b2)=$b2
  d vvv.<>r> -2 -1
  d vvv.<>r> -4 -1
  d vv.<>rV -1
  d v.<>rV -1
  d .<>rV -1
  d .<>r<> -9 -1
  d <<.<>1 -1 -11
  m soneval
  ```
  </details>

<a id="soneval{.}"></a>
- 32. soneval{.}:oneval({\$})
  <details>
  <summary><b>证明过程</b></summary>

  ```
  d :vvv>>:::d{.},<<.<>1:::d{.},<<.<>1,.=s,.=t,s()2,:soneval,<<.<>2 $ #1 #2 #3
  m soneval{.}
  ```
  </details>

<a id="sisfunc_pair"></a>
- 33. sisfunc_pair:isfunc({(\$x,\$y)})
  <details>
  <summary><b>证明过程</b></summary>

  ```
  d :sisfunc::sisrel_pair:soneval{.},.&,<<.<>2 $x $y
  m sisfunc_pair
  ```
  </details>

<a id="sE!id"></a>
- 34. sE!id:(∃!\$0:(\$0=#nf(\$1,\$0)))
  <details>
  <summary><b>证明过程</b></summary>

  ```
  d dE! $0 # $0=#nf($1,$0)
  d .Erp $0=#nf($1,$0) $0 #nf($1,$0)
  d :#:::#:a7,mp:vv:>>:#:.=s,.=t,.&m2,.&,<<.<>2 -2 -1
  m sE!id
  ```
  </details>

<a id="sext"></a>
- 35. sext:(∀\$z:((\$z∈#nf(\$x,\$z))↔(\$z∈#nf(\$y,\$z))))→(#nf(\$x,\$z)=#nf(\$y,\$z))
  <details>
  <summary><b>证明过程</b></summary>

  ```
  d .aext
  d .Vcn -1 ##x
  d v.Vcn -1 ##y
  d vv>.Vcn ##x ##y ##z (##z@##x)<>(##z@##y) z
  d vv>.Vcn ##x ##y $z ($z@##x)<>($z@##y) ##z
  d vv.t -1 -2
  d vv.t -1 -4
  d v<a4 -1 #nf($y,$z)
  d <a4 -1 #nf($x,$z)
  m sext
  ```
  </details>

<a id="sdom"></a>
- 36. sdom:dom(\$r)={Pr1(\$c)|\$c∈torel(\$r)}
  <details>
  <summary><b>证明过程</b></summary>

  ```
  d v:sE!id,::dE!,<<.<>1,.&1 r d # {Pr1(c)|c@torel(r)}
  d ve<:v.<>i,<:a8,.cs -1 x x@d -1
  d :vev:#:d{|@},.<>t,<dfdom -1
  d v.Vcn -1 #
  d .Vcn -1 #r
  d vv:#:.Ecn<>,.<>t -1 #c
  d vv:#:.Ecn<>,.<>t -1 $c
  d vv:#::d{|@},.<>s,.<>t -1
  d v<sext -1
  d <a4 -1 $r
  m sdom
  ```
  </details>

<a id="storel"></a>
- 37. storel:torel(\$r)={\$c∈\$r|ispair(\$c)}
  <details>
  <summary><b>证明过程</b></summary>

  ```
  d v.Erp r (Vc:(((c@r)&ispair(c))>(c@f))) f r
  d v::#:v>.&1,mp,.filter -1
  d v::dE!,<<.<>1,.&1 -1 #
  d <dftorel -1
  d .Vcn -1 #
  d vu<a4 -1 $c $c
  d vv:#::d{@|},.<>s,.<>t -1
  d v<sext -1
  d <a4 -1 $r
  m storel
  ```
  </details>

<a id="sPr1"></a>
- 38. sPr1:\$x=Pr1((\$x,\$y))
  <details>
  <summary><b>证明过程</b></summary>

  ```
  d a7 ($x,$y)
  d .Erp ($x,$y)=($x,#y) #y $y
  d mp -1 -2
  d .Erp (E#y:(($x,$y)=(#x,#y))) #x $x
  d mp -1 -2
  d <d()pr -1
  d s()1 -1
  m sPr1
  ```
  </details>

<a id="sdom_pair"></a>
- 39. sdom_pair:dom({(\$x,\$y)})={\$x}
  <details>
  <summary><b>证明过程</b></summary>

  ```
  d vvsdom #x #y {(#x,#y)} c
  d vv<:v.<>i,<:a8,.cs -1 x x@dom({(#x,#y)}) -1
  d vvv:#:d{|@},.<>t -1
  d vvv:storel,<<a8 -1 {(#x,#y)} c 0
  d vvvvd{@|} x1 y2 x c c {(x1,y2)} ispair(c)
  d vvvv.<>i x1 y2 x c Pr1(c)=x
  d vvvv.<>r& -2 -1
  d vvv.<>rE -1
  d vu<a4 -1 #y #y
  d u<a4 -1 #x #x
  d vvv.<>t -7 -1
  d vvvvd{.} x1 y1 x c c (x1,y1)
  d vvvv.<>i x1 y1 x c ispair(c)
  d vvvv.<>r& -2 -1
  d vvvv.<>i x1 y1 x c Pr1(c)=x
  d vvvv.<>r& -2 -1
  d vvv.<>rE -1
  d vu<a4 -1 #y #y
  d u<a4 -1 #x #x
  d vvv.<>t -9 -1
  d vvvv>.&1 x1 y1 x c c=(x1,y1) ispair(c)
  d vvvv.i x1 y1 x c c=(x1,y1)
  d vvvv>:.=s,<:sispair_pair,<:a8,.cs x1 y1 x c c (x1,y1) x1 y1 0
  d vvvvc.& -2 -1
  d vvvv.<> -4 -1
  d vvvv.<>i x1 y1 x c Pr1(c)=x
  d vvvv.<>r& -2 -1
  d vvv.<>rE -1
  d vu<a4 -1 #y #y
  d u<a4 -1 #x #x
  d vvv.<>t -11 -1
  d vvv:#:sE=,.<>t -1
  d vvv::sPr1,.=s,<<a8 -1 #x #y 0
  d vvv:#::>.=s:>.=s,.<>,.<>t -1
  d vvv:#::d{.},.<>s,.<>t -1
  d vv<sext -1
  d v<a4 -1 $y
  d <a4 -1 $x
  m sdom_pair
  ```
  </details>

<a id="sfuncon_pair"></a>
- 40. sfuncon_pair:funcon({(\$x,\$y)},{\$x})
  <details>
  <summary><b>证明过程</b></summary>

  ```
  d :sfuncon::sisfunc_pair:sdom_pair,.&,<<.<>2 $x $y
  m sfuncon_pair
  ```
  </details>

<a id="sUs"></a>
- 41. sUs:(\$xU\$y)=(\$yU\$x)
  <details>
  <summary><b>证明过程</b></summary>

  ```
  d :v::dU::>.|s:>.|s,.<>,.<>t::dU,.<>s,.<>t,<sext $x # $y
  m sUs
  ```
  </details>

<a id="sU{}"></a>
- 42. sU{}:(\$U{})=\$
  <details>
  <summary><b>证明过程</b></summary>

  ```
  d ::vvdU,vv:#::::d{},.Ve,<:>::d|,<<.<>1,<.a31,.cs:>.|1,.<>,.<>t,v<sext a a
  d <a4 -1 $
  m sU{}
  ```
  </details>

<a id="srestr"></a>
- 43. srestr:restr(\$r,#nf(\$a,\$c))={\$c∈torel(\$r)|(Pr1(\$c)∈#nf(\$a,\$c))}
  <details>
  <summary><b>证明过程</b></summary>

  ```
  d vv.Erp a r (Vc:(((c@torel(r))&(Pr1(c)@a))>(c@g))) g r
  d vvv.i a r c (c@torel(r))&(Pr1(c)@a)
  d vvvc:storel:.&1,<<a8 -1 r c 0
  d vvvc::d{@|},<<.<>1,.&1 -1
  d vv:mp,.filter -4 -1
  d vv::dE!,<<.<>1,.&1 -1 #
  d <dfrestr -1
  d u<a4 -1 #a #a
  d vu<a4 -1 #r #r
  d vvu<a4 -1 $c $c
  d vvv:#::d{@|},.<>s,.<>t -1
  d vv<sext -1
  d v<a4 -1 $r
  d <a4 -1 #nf($a,$c)
  m srestr
  ```
  </details>

<a id="sdom_restr"></a>
- 44. sdom_restr:dom(restr(\$r,\$a))=(dom(\$r)I\$a)
  <details>
  <summary><b>证明过程</b></summary>

  ```
  d vvv:a7:sdom,.=r@ #r #a x x restr(#r,#a) c
  d vvv:#:d{|@},.<>t -1
  d vvv:storel,<<a8 -1 restr(#r,#a) c 0
  d vvv:#::v:d{@|}:.<>i,.<>r&,.<>rE,.<>t -1
  d vvv:srestr,<<a8 -1 #r #a c 0
  d vvv:#::v::d{@|}:.<>i,.<>r&:.<>i,.<>r&,.<>rE,.<>t -1
  d vvvv.i #r #a x c (((c@torel(#r))&(Pr1(c)@#a))&ispair(c))&(Pr1(c)=x)
  d vvvvc::::.&1,.&1,.&1::.&1,.&2,.&::.&2:::.&1,.&1,.&2,.&,.& -1 -1 -1 -1
  d vvvv.i #r #a x c ((c@torel(#r))&ispair(c))&((Pr1(c)=x)&(Pr1(c)@#a))
  d vvvvc::::.&1,.&1::.&2,.&2,.&::.&1,.&2,.&::.&2,.&1,.& -1 -1 -1 -1
  d vvvv.<> -3 -1
  d vvv.<>rE -1
  d vvv.<>t -7 -1
  d vvvv:a8,.&m2 #r #a x c Pr1(c) x Pr1(c)@#a 0
  d vvvv>.&1 #r #a x c Pr1(c)=x Pr1(c)@#a
  d vvvvc.& -1 -2
  d vvvv:>:.=s,<a8,.&m2 #r #a x c Pr1(c) x x@#a 0
  d vvvv>.&1 #r #a x c Pr1(c)=x x@#a
  d vvvvc.& -1 -2
  d vvvv.<> -4 -1
  d vvvv:.<>i,.<>r& -1 (c@torel(#r))&ispair(c)
  d vvv.<>rE -1
  d vvv.<>t -10 -1
  d vvv:#::v::::a7:storel,.=r@:d{@|},.<>t:.<>i,.<>r&:.<>i,.<>r&,.<>rE,.<>t -1
  d vvv:#::v::>.&1:::>.&1:>.&2,c.&:>.&2,c.&,.<>:.<>i,.<>r&,.<>rE,.<>t -1
  d vvv:#:::v:::a7:storel,.=r@:d{@|},.<>t:.<>i,.<>r&,.<>rE,.<>s,.<>t -1
  d vvv:#::v:::>.&1:>:.&2,.&1,c.&:>:.&2,.&2,c.&:>.&a,.<>,.<>rE,.<>t -1
  d vvv:#:.E&nf,.<>t -1
  d vvv:#:::d{|@}:.<>i,.<>r&,.<>s,.<>t -1
  d vvv:#::::a7:sdom,.=r@:.<>i,.<>r&,.<>s,.<>t -1
  d vvv:#::dI,.<>s,.<>t -1
  d vvv::srestr,.=s,<<a8 -1 c #r #a 0
  d vv<sext -1
  d v<a4 -1 $a
  d <a4 -1 $r
  m sdom_restr
  ```
  </details>

<a id="sI{}"></a>
- 45. sI{}:(\$I{})={}
  <details>
  <summary><b>证明过程</b></summary>

  ```
  d ::vvdI,vv:#::>.&2:::d{},.Ve,.>FU,.<>,.<>t,v<sext a a
  d <a4 -1 $
  m sI{}
  ```
  </details>

<a id="sisrel_restr"></a>
- 46. sisrel_restr:isrel(\$r)→isrel(restr(\$r,\$a))
  <details>
  <summary><b>证明过程</b></summary>

  ```
  d vvv::a7:srestr,.=r@,<.<>1 r a c c r a c
  d vvv:#::d{@|},<.<>1,.t -1
  d vvvc.&1 -1
  d vv<a1 -1 isrel(r)
  d vv.i r a isrel(r)
  d vvc:sisrel,<<.<>1 -1 c
  d vvcv:::::a7:storel,.=r@:d{@|},.<>t,<.<>1,c.&1,.t -1
  d vvcv.t -4 -1
  d vvc:sisrel,<<.<>2 -1
  d u<a4 -1 # #
  d v<a4 -1 $a
  d <a4 -1 $r
  m sisrel_restr
  ```
  </details>

<a id="soneval_restr"></a>
- 47. soneval_restr:oneval(\$r)→oneval(restr(\$r,\$a))
  <details>
  <summary><b>证明过程</b></summary>

  ```
  d vv.i r a oneval(r)
  d vvc::<a6,<a6,<a6 -1 n p q
  d vvcvvv<a1 -1 (n,q)@restr(r,a)
  d vvcvvv<a1 -1 (n,p)@restr(r,a)
  d vvvvvv::::a7:storel,.=r@:d{@|},.<>t,<.<>1,c.&1 r a n p q x x r
  d vvvvv<a4 -1 (n,p)
  d vvvvv<a1 -1 (n,p)@restr(r,a)
  d vvvvvv:::a7:srestr,.=r@:d{@|},.<>t,<.<>1 r a n p q x x r a
  d vvvvv<a4 -1 (n,p)
  d vvvvv<a1 -1 (n,p)@restr(r,a)
  d vvvvv.i r a n p q (n,p)@restr(r,a)
  d vvvvvc:mp,.&1 -2 -1
  d vvvvvcmp -6 -1
  d vvvvvc<a1 -1 (n,q)@restr(r,a)
  d vv<a1 -1 oneval(r)
  d vvvvv<a4 -11 (n,q)
  d vvvvv<a1 -1 (n,q)@restr(r,a)
  d vvvvv<a4 -10 (n,q)
  d vvvvv<a1 -1 (n,q)@restr(r,a)
  d vvvvv.i r a n p q (n,q)@restr(r,a)
  d vvvvvc:mp,.&1 -2 -1
  d vvvvvcmp -5 -1
  d vvvvv<a1 -1 (n,p)@restr(r,a)
  d vv<a1 -1 oneval(r)
  d vvcvvvcc<<::::soneval,<<.<>1,.Ve,.Ve,.Ve -21 -10 -1
  d vvc:soneval,<<.<>2 -1
  d u<a4 -1 # #
  d v<a4 -1 $a
  d <a4 -1 $r
  m soneval_restr
  ```
  </details>

<a id="simage"></a>
- 48. simage:image(\$r,\$a)=range(restr(\$r,\$a))
  <details>
  <summary><b>证明过程</b></summary>

  ```
  d vv:sE!id,::dE!,<<.<>1,.&1 a r d # range(restr(r,a))
  d <dfimage -1
  d u<a4 -1 # #
  d v<a4 -1 $r
  d <a4 -1 $a
  m simage
  ```
  </details>

<a id="sisrel_torel="></a>
- 49. sisrel_torel=:isrel(\$r)→(torel(\$r)=\$r)
  <details>
  <summary><b>证明过程</b></summary>

  ```
  d v.i r isrel(r)
  d vc:sisrel,<<.<>1 -1 c
  d v:storel:v.<>i,<<a8 r c c@torel(r) r c -1
  d vv:#:d{@|},.<>t -1
  d v<a1 -1 isrel(r)
  d vcv<<::::::cc.i::ca1,.cs,ccc.<>TT,ccc<a1,ccc<a1::::cc.i:::ca1,.cs:ca1,ccc.&,ccc.<>FT,ccc.>FU,ccc<a1,cc.m2:::::cc.i::ca1,.cs,ccc.<>TT,ccc<a1,ccc<a1::::ca1,.cs:ca1,ccc.>TF,ccc.>FU,cc.m2,c.m2::::::cc.i:::ca1,.cs,ccc.&n1,ccc.<>TF,ccc.>FU,ccc<a1::::cc.i::ca1,.cs,ccc.<>FF,ccc<a1,ccc<a1,cc.m2:::::cc.i:::ca1,.cs,ccc.&n1,ccc.<>TF,ccc.>FU,ccc<a1::::cc.i::ca1,.cs,ccc.<>FF,ccc<a1,ccc<a1,cc.m2,c.m2,.m2 -4 -1
  d vc<sext -1
  d <a4 -1 $r
  m sisrel_torel=
  ```
  </details>

<a id="storel_Pr1"></a>
- 50. storel_Pr1:(\$c∈torel(\$r))→(Pr1(\$c)∈dom(\$r))
  <details>
  <summary><b>证明过程</b></summary>

  ```
  d vv:sdom,<:.<>i,<:a8,.cs c r Pr1(c)@dom(r) r a -1
  d vv:#:d{|@},.<>t -1
  d vv<a1 -1 c@torel(r)
  d vv.Erp c r (a@torel(r))&(Pr1(a)=Pr1(c)) a c
  d vv<a1 -1 c@torel(r)
  d vv.i c r c@torel(r)
  d vvc:#::#:a7,.&,mp -2 -1
  d vvc<<.<>2 -5 -1
  d u<a4 -1 # #
  d v<a4 -1 $r
  d <a4 -1 $c
  m storel_Pr1
  ```
  </details>

<a id="sapply"></a>
- 51. sapply:(\$x∈dom(\$r))→((\$x,apply(\$r,\$x))∈\$r)
  <details>
  <summary><b>证明过程</b></summary>

  ```
  d vv.Enf> x r y #nf(x,y)@dom(#nf(r,y)) (#nf(x,y),y)@#nf(r,y)
  d vvv.Erp x r c (x,y)@r y Pr2(c)
  d vvv<a1 -1 (c@torel(r))&(Pr1(c)=x)
  d vv<a1 -1 x@dom(r)
  d vvv.i x r c (c@torel(r))&(Pr1(c)=x)
  d vvvc:.&2:::sispair:::d{@|}:::a7:storel,.=r@:.&1,<<.<>1,<<.<>1,.&2,<<.<>1,<d()pr,<<a8 -1 -1 # # 0
  d vvvc:#:::d{@|}:::a7:storel,.=r@:.&1,<<.<>1,<<.<>1,.&1,<<a8 -1 -2 0
  d vv<a1 -1 x@dom(r)
  d vv.i x r x@dom(r)
  d vvc:::a7:sdom,.=r@,<<.<>1,:d{|@},<<.<>1 -1 c
  d vvc::vcmp,.Emp,.Ee -7 -3 -1
  d vv<<.<>2 -11 -1
  d :vve:#::sRel,<.<>2,.t,<dfapply -1
  d u<a4 -1 # #
  d v<a4 -1 $r
  d <a4 -1 $x
  d :#::sRel,<.<>1,.t -1
  m sapply
  ```
  </details>

<a id="sapply_pair@"></a>
- 52. sapply_pair@:isfunc(\$r)→(((\$x,\$y)∈\$r)→(apply(\$r,\$x)=\$y))
  <details>
  <summary><b>证明过程</b></summary>

  ```
  d vvv.i x y r isfunc(r)
  d vvvc::soneval:::sisfunc,<<.<>1,.&2,<<.<>1,.Ve -1 x p q
  d vvvc<a4 -1 apply(r,x)
  d vvvc<a4 -1 y
  d vvvc<a1 -1 (x,y)@r
  d vvvv:a7:storel,.=r@ x y r c c r c
  d vvvv:#:d{@|},.<>t -1
  d vvv<a4 -1 (x,y)
  d vvv<a1 -1 (x,y)@r
  d vvv.i x y r (x,y)@r
  d vvvsispair_pair x y r x y
  d vvv<a1 -1 (x,y)@r
  d vvvc:#:.&,<<.<>2 -4 -3 -1
  d vvvc<storel_Pr1 -1
  d vvvc::sPr1,.=s,<<a8 -1 x y 0
  d vvvc<sapply -1
  d vvv<a1 -1 isfunc(r)
  d vvv<a1 -8 isfunc(r)
  d vvvcc:mp,mp -14 -2 -1
  d u<a4 -1 #x #x
  d vu<a4 -1 #y #y
  d vv<a4 -1 $r
  d v<a4 -1 $y
  d <a4 -1 $x
  m sapply_pair@
  ```
  </details>

<a id="srange"></a>
- 53. srange:range(\$r)={Pr2(\$c)|\$c∈torel(\$r)}
  <details>
  <summary><b>证明过程</b></summary>

  ```
  d v:sE!id,::dE!,<<.<>1,.&1 r d # {Pr2(c)|c@torel(r)}
  d ve<:v.<>i,<:a8,.cs -1 x x@d -1
  d :vev:#:d{|@},.<>t,<dfrange -1
  d v.Vcn -1 #
  d .Vcn -1 #r
  d vv:#:.Ecn<>,.<>t -1 #c
  d vv:#:.Ecn<>,.<>t -1 $c
  d vv:#::d{|@},.<>s,.<>t -1
  d v<sext -1
  d <a4 -1 $r
  m srange
  ```
  </details>

<a id="sPr2"></a>
- 54. sPr2:\$y=Pr2((\$x,\$y))
  <details>
  <summary><b>证明过程</b></summary>

  ```
  d a7 ($x,$y)
  d .Erp ($x,$y)=($x,#y) #y $y
  d mp -1 -2
  d .Erp (E#y:(($x,$y)=(#x#,#y))) #x# $x
  d mp -1 -2
  d <d()pr -1
  d s()2 -1
  m sPr2
  ```
  </details>

<a id="s{|@}cn"></a>
- 55. s{|@}cn:{#nf(\$0,\$z)|#nf(\$x,\$z)∈#nf(\$y,\$x,\$z)}={#rp(#nf(\$0,\$z),#nf(\$x,\$z),#nf(\$z,\$x))|#nf(\$z,\$x)∈#nf(\$y,\$x,\$z)}
  <details>
  <summary><b>证明过程</b></summary>

  ```
  d vd{|@} ##o ##o #nf($x,$z) #nf($y,$x,$z) #nf($0,$z)
  d v.Ecn<> ##o #nf($x,$z) (#nf($x,$z)@#nf($y,$x,$z))&(#nf($0,$z)=##o) #nf($z,$x)
  d vd{|@} ##o ##o #nf($z,$x) #nf($y,$x,$z) #rp(#nf($0,$z),#nf($x,$z),#nf($z,$x))
  d v.<>s -1
  d v.<>t -4 -3
  d v.<>t -1 -2
  d <sext -1
  m s{|@}cn
  ```
  </details>

<a id="srange{|@}"></a>
- 56. srange{|@}:isfunc(#nf(\$r,\$ζ))→(range(#nf(\$r,\$ζ))={apply(#nf(\$r,\$ζ),\$ζ)|\$ζ∈dom(#nf(\$r,\$ζ))})
  <details>
  <summary><b>证明过程</b></summary>

  ```
  d vvv.Erp r x c (ζ@dom(r))&(apply(r,ζ)=x) ζ Pr1(c)
  d vvv<a1 -1 (c@torel(r))&(Pr2(c)=x)
  d v<a1 -1 isfunc(r)
  d v.i r isfunc(r)
  d vc<a6 -1 x
  d vcv<a6 -1 c
  d vcvv::sisfunc,<<.<>1,.&1 -1
  d vcvv<a1 -1 (c@torel(r))&(Pr2(c)=x)
  d vvv.i r x c (c@torel(r))&(Pr2(c)=x)
  d vvvc:::a7:storel,.=r@:d{@|},.<>t:.&1,<<.<>1 -1
  d v<a1 -1 isfunc(r)
  d vcvvc::a7:<sisrel_torel=,.=r@:.&1,<<.<>2 -4 -1
  d vcvvc<storel_Pr1 -1
  d vcvv<a1 -8 (c@torel(r))&(Pr2(c)=x)
  d vvvc::sispair:.&2,<<.<>1,<d()pr -5 #1 #2
  d vvvc:.&2,<<a8 -7 -1 0
  d vvvc::#:a7,.=r@:.&1,<<.<>1 -1 -8
  d v<a1 -1 isfunc(r)
  d vcvvc::a7:<sisrel_torel=,.=r@,<<.<>1 -11 -1
  d vcvvc<<sapply_pair@ -6 -1
  d vcvvc:#:.&,mp -18 -8 -1
  d vcvvc:d{|@},<<.<>2 -1
  d vcv<a1 -1 x@range(r)
  d vv.i r x x@range(r)
  d vvc:::a7:srange,.=r@:d{|@},.<>t,<<.<>1 -1 c
  d v<a1 -1 isfunc(r)
  d vcvc:.Emp,.Ee -4 -1
  d vvv.Erp r x ζ (ζ@torel(r))&(Pr2(ζ)=x) ζ (ζ,apply(r,ζ))
  d vvv<a1 -1 (ζ@dom(r))&(apply(r,ζ)=x)
  d v<a1 -1 isfunc(r)
  d vcv<a6 -26 ζ
  d vcvv::sisfunc,<<.<>1,.&1 -1
  d vcvv<a1 -1 (ζ@dom(r))&(apply(r,ζ)=x)
  d vvv.i r x ζ (ζ@dom(r))&(apply(r,ζ)=x)
  d vvvc:.&1,<sapply -1
  d v<a1 -1 isfunc(r)
  d vcvvc::a7:<sisrel_torel=,.=r@,<<.<>2 -4 -1
  d vvvc::sPr2,.=s:.&2,.=t -4 ζ
  d v<a1 -1 isfunc(r)
  d vcvvc:#:.&,mp -10 -3 -1
  d vcvvc:::a7:srange,.=r@:d{|@},.<>t,<<.<>2 -1
  d vcv<a1 -1 x@{apply(r,ζ)|ζ@dom(r)}
  d vv.i r x x@{apply(r,ζ)|ζ@dom(r)}
  d vvc:d{|@},<<.<>1 -1
  d v<a1 -1 isfunc(r)
  d vcvc:.Emp,.Ee -4 -1
  d vcv.<> -20 -1
  d vc<sext -1
  d u<a4 -1 # #
  d vc::a7:s{|@}cn,.=r=,<<.<>1 -1 #ζ
  d vc::a7:s{|@}cn,.=r=,<<.<>1 -1 $ζ
  d <a4 -1 #nf($r,$ζ)
  m srange{|@}
  ```
  </details>

<a id="s\{}"></a>
- 57. s\{}:(\$x\{})=\$x
  <details>
  <summary><b>证明过程</b></summary>

  ```
  d v::a7:d\,.=r@:d{@|},.<>t # # $x {}
  d v>.&1 # #@$x ~(#@{})
  d v>:#::d{},<a4,.& # #@$x #
  d v:#:.<>,.<>t -3 -2 -1
  d <sext -1
  m s\{}
  ```
  </details>

<a id="sapply_pair"></a>
- 58. sapply_pair:apply({(\$x,\$y)},\$x)=\$y
  <details>
  <summary><b>证明过程</b></summary>

  ```
  d vvsapply #x #y #x {(#x,#y)}
  d vv:sdom_pair,<<a8 -1 #x #y 0
  d vv:#::a7,:d{.},<<.<>2,mp -1
  d vv:d{.},<<.<>1 -1
  d vvs()2 -1
  d v<a4 -1 $y
  d <a4 -1 $x
  m sapply_pair
  ```
  </details>

<a id="s=&lt;"></a>
- 59. s=<:((\$x<\$y)∧(\$y<\$x))→(\$x=\$y)
  <details>
  <summary><b>证明过程</b></summary>

  ```
  d vvvvd< ##x ##y x y x z y
  d vvvvd< ##x ##y x y y z x
  d vvvv.<>r& -2 -1
  d vvvv.V& ##x ##y x y z (z@x)>(z@y) (z@y)>(z@x)
  d vvvv.<>s -1
  d vvvv.<>t -3 -1
  d vvvvvd& ##x ##y x y z (z@x)>(z@y) (z@y)>(z@x)
  d vvvv.<>rV -1
  d vvvv.<>t -3 -1
  d vvvv.<>i ##x ##y x y x=y
  d vvvv.<>r> -2 -1
  d vvv.<>rV -1
  d vv.<>rV -1
  d vvaExt ##x ##y
  d vv<<.<>2 -2 -1
  d vvv<a4 -1 ##y
  d vv<a4 -1 ##x
  d v<a4 -1 $y
  d <a4 -1 $x
  m s=<
  ```
  </details>

<a id="s={}"></a>
- 60. s={}:(∀x:((∀y:¬(y∈x))→(x={})))
  <details>
  <summary><b>证明过程</b></summary>

  ```
  d vs=< x x {}
  d vd< x x ## {}
  d vd< x {} ## x
  d v.<>r& -2 -1
  d vd{} ##
  d v<a4 -1 ##
  d vv.a3<> x ## ##@x ##@{}
  d vv.a3<> x ## ##@{} ##@x
  d <a6 -3 x
  d vv<a1 -1 ~(##@x)
  d vv<<.<>1 -4 -1
  d va6 x (Vy:~(y@x)) ##
  d vva4 x ## y ~(y@x) ##
  d v<a5 -1
  d v.t -3 -1
  d vcv<a1 -1 ~(##@{})
  d v.<>i x (Vy:~(y@x))
  d v.<>rV -10
  d v.<>r> -2 -1
  d v<<.<>1 -1 -4
  d v<a1 -10 (Vy:~(y@x))
  d vc.& -2 -1
  d v.<>r> -6 -19
  d v<<.<>2 -1 -2
  d v.t -1 -24
  m s={}
  ```
  </details>

<a id="schoice"></a>
- 61. schoice:((\$={})→(choice(\$)={}))∧(¬(\$={})→(choice(\$)∈\$))
  <details>
  <summary><b>证明过程</b></summary>

  ```
  d v.Erp x ((x={})>(y={}))&(~(x={})>(y@x)) y {}
  d :::#::::s={},v:<.a30,c:dE,<<.<>2,vce<a1,v::>.>FU,c:.Vnf>,<<.<>2,c:v>.&,.Emp,v::>:ca7::<.ni,.>FU,.&,.t:#::d|:.i,<<.<>2,<.|m,<dfchoice,<a4 -1 $
  m schoice
  ```
  </details>

<a id="ssucc_ord"></a>
- 62. ssucc_ord:succ_ord(#nf(\$α,\$β))↔(∃\$β:((\$β∈#nf(\$α,\$β))∧(#nf(\$α,\$β)=S(\$β))))
  <details>
  <summary><b>证明过程</b></summary>

  ```
  d dvsucc_ord
  d u<a4 -1 # #
  d v:#:.Ecn<>,.<>t -1 #1
  d v:#:.Ecn<>,.<>t -1 $β
  d <a4 -1 #nf($α,$β)
  m ssucc_ord
  ```
  </details>

<a id="sisfuncU"></a>
- 63. sisfuncU:isfunc(\$a)→(isfunc(\$b)→(((dom(\$a)Idom(\$b))={})→isfunc(\$aU\$b)))
  <details>
  <summary><b>证明过程</b></summary>

  ```
  d vv.i a b isfunc(a)
  d vvc<a6 -1 c
  d vvcv:sisfunc,<<.<>1 -1
  d vvcv<a1 -1 c@a
  d vvv.i a b c c@a
  d vv<a1 -1 isfunc(a)
  d vvcvc<::sisrel:.&1,<<.<>1,.Ve -3 -1
  d vvcv<a1 -1 c@(aUb)
  d vvc<a1 -1 isfunc(b)
  d vv.i a b isfunc(b)
  d vvc<a6 -1 c
  d vvcv:sisfunc,<<.<>1 -1
  d vvcv<a1 -1 c@b
  d vvv.i a b c c@b
  d vv<a1 -1 isfunc(b)
  d vvcvc<::sisrel:.&1,<<.<>1,.Ve -3 -1
  d vvcv<a1 -1 c@(aUb)
  d vv<a1 -1 isfunc(a)
  d vvv.i a b c c@(aUb)
  d vvvc:dU,<<.<>1 -1
  d vv<a1 -1 isfunc(b)
  d vv<a1 -1 isfunc(a)
  d vvccvc<.|m -14 -5 -1
  d vvcc:sisrel,<<.<>2 -1
  d vvcc<a1 -1 (dom(a)Idom(b))={}
  d vvsoneval a b #nf(a,x,y1,y2)U#nf(b,x,y1,y2) x y1 y2
  d vv<a1 -1 (dom(a)Idom(b))={}
  d vv<a1 -1 isfunc(b)
  d vv<a1 -1 isfunc(a)
  d vvc::<a6,<a6,<a6 -29 x y1 y2
  d vvcvvv<a1 -1 (x,y2)@a
  d vvcvvv<a1 -1 (x,y1)@a
  d vvvvv.i a b x y1 y2 (x,y1)@a
  d vvvvvc<a1 -1 (x,y2)@a
  d vv<a1 -1 isfunc(a)
  d vvvvv.i a b x y1 y2 (x,y2)@a
  d vvvvv<a1 -1 (x,y1)@a
  d vv<a1 -1 isfunc(a)
  d vvcvvvcc<<::::soneval:::sisfunc,<<.<>1,.&2,<<.<>1,.Ve,.Ve,.Ve -7 -4 -1
  d vvc<a1 -1 (dom(a)Idom(b))={}
  d vvc<a1 -1 isfunc(b)
  d vvcvvv:::sisfunc,<<.<>1,.&1,<sisrel_torel= -12
  d vvvvv:sdom,<:.<>i,<:a8,.cs a b x y1 y2 x@dom(a) a c -1
  d vvvvv:#:d{|@},.<>t -1
  d vv<a1 -1 isfunc(a)
  d vvcvvv<<a8 -4 -1 0
  d vvcvvv<a1 -1 (x,y1)@a
  d vvvvv.Erp a b x y1 y2 (c@a)&(Pr1(c)=x) c (x,y1)
  d vvvvv<a1 -1 (x,y1)@a
  d vvvvv.i a b x y1 y2 (x,y1)@a
  d vvvvvc:#::#::sPr1,.=s,.&,mp -2 -1
  d vv<a1 -1 isfunc(a)
  d vvcvvvc<<.<>2 -6 -1
  d vvcvvvc<a1 -1 (x,y2)@b
  d vvc<a1 -1 (dom(a)Idom(b))={}
  d vvc<a1 -1 isfunc(b)
  d vvc::<a6,<a6,<a6 -47 x y1 y2
  d vvcvvv:::sisfunc,<<.<>1,.&1,<sisrel_torel= -1
  d vvvvv:sdom,<:.<>i,<:a8,.cs a b x y1 y2 x@dom(b) b c -1
  d vvvvv:#:d{|@},.<>t -1
  d vv<a1 -1 isfunc(b)
  d vvcvvv<<a8 -4 -1 0
  d vvcvvv<a1 -1 (x,y2)@b
  d vvvvv.Erp a b x y1 y2 (c@b)&(Pr1(c)=x) c (x,y2)
  d vvvvv<a1 -1 (x,y2)@b
  d vvvvv.i a b x y1 y2 (x,y2)@b
  d vvvvvc:#::#::sPr1,.=s,.&,mp -2 -1
  d vv<a1 -1 isfunc(b)
  d vvcvvvc<<.<>2 -6 -1
  d vvcvvv<a1 -1 (x,y1)@a
  d vvc<a1 -1 (dom(a)Idom(b))={}
  d vv<a1 -1 isfunc(a)
  d vv.i a b (dom(a)Idom(b))={}
  d vvc::<a6,<a6,<a6 -1 x y1 y2
  d vvcvvv<:.<>i,<:a8,.cs -1 x@(dom(a)Idom(b)) -1
  d vvcvvv:::.<>s:dI,.<>t,.<>rn::d{},.Ve,<<.<>1 -1
  d vvcvvv<a1 -1 (x,y2)@b
  d vvcvvv<a1 -1 (x,y1)@a
  d vv<a1 -1 isfunc(b)
  d vv<a1 -1 isfunc(a)
  d vvcccvvvcc:.&,.m -25 -9 -1 y1=y2
  d vvcccvvvc.|m -41 -1
  d vvcvvv:::sisfunc,<<.<>1,.&1,<sisrel_torel= -53
  d vvvvv:sdom,<:.<>i,<:a8,.cs a b x y1 y2 x@dom(a) a c -1
  d vvvvv:#:d{|@},.<>t -1
  d vv<a1 -1 isfunc(a)
  d vvcvvv<<a8 -4 -1 0
  d vvcvvv<a1 -1 (x,y2)@a
  d vvvvv.Erp a b x y1 y2 (c@a)&(Pr1(c)=x) c (x,y2)
  d vvvvv<a1 -1 (x,y2)@a
  d vvvvv.i a b x y1 y2 (x,y2)@a
  d vvvvvc:#::#::sPr1,.=s,.&,mp -2 -1
  d vv<a1 -1 isfunc(a)
  d vvcvvvc<<.<>2 -6 -1
  d vvcvvv<a1 -1 (x,y1)@b
  d vvc<a1 -1 (dom(a)Idom(b))={}
  d vvc<a1 -1 isfunc(b)
  d vvcvvv:::sisfunc,<<.<>1,.&1,<sisrel_torel= -41
  d vvvvv:sdom,<:.<>i,<:a8,.cs a b x y1 y2 x@dom(b) b c -1
  d vvvvv:#:d{|@},.<>t -1
  d vv<a1 -1 isfunc(b)
  d vvcvvv<<a8 -4 -1 0
  d vvcvvv<a1 -1 (x,y1)@b
  d vvvvv.Erp a b x y1 y2 (c@b)&(Pr1(c)=x) c (x,y1)
  d vvvvv<a1 -1 (x,y1)@b
  d vvvvv.i a b x y1 y2 (x,y1)@b
  d vvvvvc:#::#::sPr1,.=s,.&,mp -2 -1
  d vv<a1 -1 isfunc(b)
  d vvcvvvc<<.<>2 -6 -1
  d vvcvvvc<a1 -1 (x,y2)@a
  d vvc<a1 -1 (dom(a)Idom(b))={}
  d vv<a1 -1 isfunc(a)
  d vvcvvv<:.<>i,<:a8,.cs -39 x@(dom(a)Idom(b)) -1
  d vvcvvv:::.<>s:dI,.<>t,.<>rn::d{},.Ve,<<.<>1 -1
  d vvcvvv<a1 -1 (x,y2)@a
  d vvcvvv<a1 -1 (x,y1)@b
  d vv<a1 -1 isfunc(b)
  d vv<a1 -1 isfunc(a)
  d vvcccvvvcc:.&,.m -22 -7 -1 y1=y2
  d vvcvvv<a1 -63 (x,y2)@b
  d vvcvvv<a1 -1 (x,y1)@b
  d vvvvv.i a b x y1 y2 (x,y1)@b
  d vvvvvc<a1 -1 (x,y2)@b
  d vv<a1 -1 isfunc(b)
  d vvvvv.i a b x y1 y2 (x,y2)@b
  d vvvvv<a1 -1 (x,y1)@b
  d vv<a1 -1 isfunc(b)
  d vvcvvvcc<<::::soneval:::sisfunc,<<.<>1,.&2,<<.<>1,.Ve,.Ve,.Ve -7 -4 -1
  d vvc<a1 -1 (dom(a)Idom(b))={}
  d vv<a1 -1 isfunc(a)
  d vvcccvvvc.|m -12 -1
  d vvcccvvv.|m -50 -1
  d vvcccvvv::.<>i::dU:.<>i,.<>r>,.<>r>,<<.<>2 -1
  d vvcccvvv::dU:.<>i,.<>r>,<<.<>2 -1
  d vvccc<<.<>2 -106 -1
  d vvccc:sisfunc:.&,<<.<>2 -111 -1
  d u<a4 -1 # #
  d v<a4 -1 $b
  d <a4 -1 $a
  m sisfuncU
  ```
  </details>

<a id="sdomU"></a>
- 64. sdomU:dom(\$aU\$b)=(dom(\$a)Udom(\$b))
  <details>
  <summary><b>证明过程</b></summary>

  ```
  d vv:sdom,<:v.<>i,<:a8,.cs a b x x@dom(aUb) aUb c -1
  d vvv:#:d{|@},.<>t -1
  d vvv:#::v::a7:storel,.=r@:.<>i,.<>r&,.<>rE,.<>t -1 c
  d vvv:#::v:d{@|}:.<>i,.<>r&,.<>rE,.<>t -1
  d vvv:#::v::dU:.<>i,.<>r&:.<>i,.<>r&,.<>rE,.<>t -1
  d vvv:#::v:::::.i,<a1::.i,c<a1,cc:::#:.&2,.&,<.ni,.>FU:::.i,<a1::.i,c<a1,cc::#:.&2,.&,<a1:.i,c:d|::#:#:.&1,<.|m,<<.<>2:::.i:.i,c::.&1,.|1:.&2,.&::.i:.i,c::.&1,.|2:.&2,.&,.|m,.<>:.<>i,.<>r&,.<>rE,.<>t -1
  d vvv:#::v::::.i,<a1::.i,c<a1,cc:::#:.&2,.&,<.ni,.>FU:::.i,<a1::.i,c<a1,cc::#:.&2,.&,<a1:.i,c:d|::#:#:.&1,<.|m,<<.<>2:::.i:.i,c::.&1,.|1:.&2,.&::.i:.i,c::.&1,.|2:.&2,.&,.|m,.<>,.<>rE,.<>t -1
  d vvv:#:.E|,.<>t -1
  d vvv:#:::v::d{@|},.<>s:.<>i,.<>r&,.<>rE:.<>i,.<>r|,.<>t -1
  d vvv:#:::v:::a7:storel,.=r@,.<>s:.<>i,.<>r&,.<>rE:.<>i,.<>r|,.<>t -1
  d vvv:#:::d{|@},.<>s:.<>i,.<>r|,.<>t -1
  d vvv:#::::a7:sdom,.=r@,.<>s:.<>i,.<>r|,.<>t -1
  d vvv:#::.<>i::v::d{@|},.<>s:.<>i,.<>r&,.<>rE,.<>r|,.<>t -1
  d vvv:#::.<>i::v:::a7:storel,.=r@,.<>s:.<>i,.<>r&,.<>rE,.<>r|,.<>t -1
  d vvv:#::.<>i::d{|@},.<>s,.<>r|,.<>t -1
  d vvv:#::.<>i:::a7:sdom,.=r@,.<>s,.<>r|,.<>t -1
  d vvv:#::dU,.<>s,.<>t -1
  d vv<sext -1
  d u<a4 -1 # #
  d v<a4 -1 $b
  d <a4 -1 $a
  m sdomU
  ```
  </details>

<a id="sapplyU1"></a>
- 65. sapplyU1:isfunc(\$a)→(isfunc(\$b)→(((dom(\$a)Idom(\$b))={})→((\$r∈dom(\$a))→(apply(\$aU\$b,\$r)=apply(\$a,\$r)))))
  <details>
  <summary><b>证明过程</b></summary>

  ```
  d vvv.i a b x isfunc(a)
  d vvvc<a1 -1 (dom(a)Idom(b))={}
  d vvvc<a1 -1 isfunc(b)
  d vvv.i a b x isfunc(b)
  d vvvc<a1 -1 (dom(a)Idom(b))={}
  d vvv<a1 -1 isfunc(a)
  d vvv.i a b x (dom(a)Idom(b))={}
  d vvv<a1 -1 isfunc(b)
  d vvv<a1 -1 isfunc(a)
  d vvvccc<<<sisfuncU -7 -4 -1
  d vvvccc::soneval:::sisfunc,<<.<>1,.&2,<<.<>1,.Ve -1 x p q
  d vvvccc<a4 -1 apply(aUb,x)
  d vvvccc<a4 -1 apply(a,x)
  d vvvccc<a1 -1 x@dom(a)
  d vvvsdomU a b x a b
  d vvv<a1 -1 x@dom(a)
  d vvv.i a b x x@dom(a)
  d vvvc:dU:.|1,<<.<>2 -1 dom(b)
  d vvvc:.=s,<<a8 -3 -1 0
  d vvvc<sapply -1
  d vvv<a1 -1 (dom(a)Idom(b))={}
  d vvv<a1 -1 isfunc(b)
  d vvv<a1 -1 isfunc(a)
  d vvvc<sapply -7
  d vvvc:dU:.|1,<<.<>2 -1 b
  d vvv<a1 -1 (dom(a)Idom(b))={}
  d vvv<a1 -1 isfunc(b)
  d vvv<a1 -1 isfunc(a)
  d vvvcccc:mp,mp -15 -6 -1
  d u<a4 -1 #a #a
  d vu<a4 -1 #b #b
  d vv<a4 -1 $r
  d v<a4 -1 $b
  d <a4 -1 $a
  m sapplyU1
  ```
  </details>

<a id="sIs"></a>
- 66. sIs:(\$xI\$y)=(\$yI\$x)
  <details>
  <summary><b>证明过程</b></summary>

  ```
  d :v::dI::>.&s:>.&s,.<>,.<>t::dI,.<>s,.<>t,<sext $x # $y
  m sIs
  ```
  </details>

<a id="sord@I"></a>
- 67. sord@I:ord(\$y)→((\$x∈\$y)→((\$xI\$y)=\$x))
  <details>
  <summary><b>证明过程</b></summary>

  ```
  d vvv>::dI,<<.<>1,.&1 x y a a x y
  d vv<a1 -1 x@y
  d vv<a1 -1 ord(y)
  d vv.i x y ord(y)
  d vvc<a1 -1 x@y
  d vv.i x y x@y
  d vv<a1 -1 ord(y)
  d vvcc:d<:<::strans:::sord,<<.<>1,.&1,<<.<>1,.Ve,<<.<>1 -3 -1 a #1 #2
  d vvccv:.i,c:dI:.&,<<.<>2 -1
  d vvccv.<> -7 -1
  d vvcc<sext -1
  d u<a4 -1 # #
  d v<a4 -1 $y
  d <a4 -1 $x
  m sord@I
  ```
  </details>

<a id="s&lt;S"></a>
- 68. s<S:\$<S(\$)
  <details>
  <summary><b>证明过程</b></summary>

  ```
  d v:dS:d<,<<a8 x x a S(x) x -1
  d vv>:dU:.|1,<<.<>2 x a a x {x}
  d v<<.<>2 -2 -1
  d <a4 -1 $
  m s<S
  ```
  </details>

<a id="strans@t"></a>
- 69. strans@t:trans(\$α)→((\$x∈\$α)→((\$y∈\$x)→(\$y∈\$α)))
  <details>
  <summary><b>证明过程</b></summary>

  ```
  d vvv.i α x y trans(α)
  d vvvc<a1 -1 x@α
  d vvv.i α x y x@α
  d vvv<a1 -1 trans(α)
  d vvvcc<::strans,<<.<>1,.Ve -3 -1
  d vvvcc<a1 -1 y@x
  d vvv.i α x y y@x
  d vvv<a1 -1 x@α
  d vvv<a1 -1 trans(α)
  d vvvccc<::d<,<<.<>1,.Ve -4 -1
  d vu<a4 -1 #x #x
  d u<a4 -1 #α #α
  d vv<a4 -1 $y
  d v<a4 -1 $x
  d <a4 -1 $α
  m strans@t
  ```
  </details>

---

> 第 1/6 篇。正文中的 `$` 已转义为 `\$`, 不会触发公式渲染; 代码块内为原文。
> 命令可直接粘贴进游戏命令框；编号是相对编号，从空定理表开始逐行执行即可复现。


- [第一章 命题逻辑](https://hedgedoc.envs.net/IU_LnfotQT2iZjdZId9YFw)
- [第二章 一阶逻辑](https://hedgedoc.envs.net/L8W6ggVbSAOvS451Gs6PHw)
- [第三章 皮亚诺算术](https://hedgedoc.envs.net/oFtjqCXESCirxALGiuvRbw)
- [第四章 ZFC](https://hedgedoc.envs.net/ljOPRep8Qi6hXUek3BvMSg)
- [第五章 数系](https://hedgedoc.envs.net/zvcyamTRRwaRHnGHfEh2kQ)
- [第六章 类型论Σ依赖和前后](https://hedgedoc.envs.net/VlrYi5xMRxqt1FsZgqX_5A)
- [第七章 类型论W良基树前后](https://hedgedoc.envs.net/swx1zhnqS1ShQBuEbePFNQ)
- [第八章 同伦类型论(第1部分)](https://hedgedoc.envs.net/sCGKhuBrSzyRVRMCHG_X1g)
- [第八章 同伦类型论(第2部分)](https://hedgedoc.envs.net/H0kQsIfGQYSLwB-WUnLYxQ)
- [附录](https://hedgedoc.envs.net/h0sDOLJdRUy0TUkqEKNT3g)

# Deductrium 攻略 · 良序定理（第 2/6 篇）

> 承接第 1 篇；本篇：70. sapply_restr ～ 99. sapplyU2。
> 第 1 篇有前言、符号定义与完整定理栈。

## 证明（续）

<a id="sapply_restr"></a>
- 70. sapply_restr:isfunc(\$r)→((\$x∈dom(restr(\$r,\$a)))→(apply(restr(\$r,\$a),\$x)=apply(\$r,\$x)))
  <details>
  <summary><b>证明过程</b></summary>

  ```
  d vvv.i x a r isfunc(r)
  d vvvc:sisfunc,<<.<>1 -1
  d vvvc::soneval:.&2,<<.<>1,.Ve -1 x p q
  d vvvc<a4 -1 apply(restr(r,a),x)
  d vvvc<a4 -1 apply(r,x)
  d vvvc<a1 -1 x@dom(restr(r,a))
  d vvvv::::a7:storel,.=r@:d{@|},.<>t,<.<>1,c.&1 x a r c c r
  d vvv<a4 -1 (x,apply(restr(r,a),x))
  d vvv<a1 -1 x@dom(restr(r,a))
  d vvvv:d{@|},<.<>1 x a r c c torel(r) Pr1(c)@a
  d vvv<a4 -1 (x,apply(restr(r,a),x))
  d vvv<a1 -1 x@dom(restr(r,a))
  d vvv.i x a r x@dom(restr(r,a))
  d vvvc<sapply -1
  d vvvc::a7:srestr,.=r@,<<.<>1 -1 c
  d vvvcmp -4 -1
  d vvvc:#:.&1,mp -8 -1
  d vvv<a1 -1 isfunc(r)
  d vvvc:dI:::a7:sdom_restr,.=r@,<<.<>1,<<.<>1 -6
  d vvvc:.&1,<sapply -1
  d vvv<a1 -1 isfunc(r)
  d vvvcc:mp,mp -16 -4 -1
  d u<a4 -1 #x #x
  d vu<a4 -1 #a #a
  d vv<a4 -1 $r
  d v<a4 -1 $a
  d <a4 -1 $x
  m sapply_restr
  ```
  </details>

<a id="s{|@}="></a>
- 71. s{|@}=:{\$0|\$x∈#nf(\$a,\$x)}={\$1|\$x∈#nf(\$a,\$x)}
  条件: (∀\$x:((\$x∈#nf(\$a,\$x))→(\$0=\$1)))
  <details>
  <summary><b>证明过程</b></summary>

  ```
  hyp (V$x:(($x@#nf($a,$x))>($0=$1)))
  d :<a6,vv:>.&1,.t 0 # $0=#
  d vv:>.&2,c:.=s,:.=t,.=s -1
  d vv:>.&1,c.& -1
  d :<a6,vv:>.&1,.t 0 # $1=#
  d vv:#:>.&2,c.=t -1
  d vv:>.&1,c.& -1
  d vv.<> -4 -1
  d v.<>rE -1
  d v::d{|@},.<>t::d{|@},.<>s,.<>t -1
  d <sext -1
  m s{|@}=
  ```
  </details>

<a id="sIi"></a>
- 72. sIi:(\$I\$)=\$
  <details>
  <summary><b>证明过程</b></summary>

  ```
  d ::vvdI,vv:#::>.&1::>>.&,:#:.i,cmp,.<>,.<>t,v<sext a a #
  d <a4 -1 $
  m sIi
  ```
  </details>

<a id="sn@self"></a>
- 73. sn@self:¬(\$∈\$)
  <details>
  <summary><b>证明过程</b></summary>

  ```
  d sn@@self $ $
  d :::>.&1::>>.&,:#:.i,cmp,.<>,.<>rn,<<.<>1 -1
  m sn@self
  ```
  </details>

<a id="sfunconS"></a>
- 74. sfunconS:funcon(\$t,\$x)→(¬(\$x∈dom(\$t))→funcon(\$tU{(\$x,\$y)},S(\$x)))
  <details>
  <summary><b>证明过程</b></summary>

  ```
  d vvv.i t x y funcon(t,x)
  d vvvc:sfuncon,<<.<>1 -1
  d vvvsfuncon_pair t x y x y
  d vvv:sfuncon,<<.<>1 -1
  d vvv<a1 -1 funcon(t,x)
  d vvvs={} t x y
  d vvv<a4 -1 xI{x}
  d vvvv.i t x y z z@(xI{x})
  d vvvvc:dI,<<.<>1 -1
  d vvvvc::d{.}:.&2,<<.<>1:.&1,<<a8 -1 -1 0
  d vvvvsn@self t x y z x
  d vvvv<a1 -1 z@(xI{x})
  d vvvvc.m -3 -1 ~(z@(xI{x}))
  d vvvv<.a30 -1
  d vvvv<.mn -1
  d vvvu<a4 -1 y y
  d vvvmp -10 -1
  d vvv<a1 -1 funcon(t,x)
  d vvvc::.&2,.=s,<<a8 -17 -1 1
  d vvvc::.&2,.=s,<<a8 -15 -1 0
  d vvvc:.&1:.&1,<<<sisfuncU -19 -16 -1
  d vvvsdomU t x y t {(x,y)}
  d vvv<a1 -1 funcon(t,x)
  d vvvc:.&2,<<a8 -22 -1 0
  d vvvc:.&2,<<a8 -20 -1 0
  d vvvc::dS,.=s,<<a8 -1 x 0
  d vvvc:sfuncon:.&,<<.<>2 -6 -1
  d vvvc<a1 -1 ~(x@dom(t))
  d u<a4 -1 #t #t
  d vu<a4 -1 #x #x
  d vv<a4 -1 $y
  d v<a4 -1 $x
  d <a4 -1 $t
  m sfunconS
  ```
  </details>

<a id="sIS"></a>
- 75. sIS:(\$xIS(\$x))=\$x
  <details>
  <summary><b>证明过程</b></summary>

  ```
  d vv>::dI,<<.<>1,.&1 x a a x S(x)
  d v::d<:s<S,<<.<>1,v:.i,c:dI:.&,<<.<>2 x a x
  d v:v.<>,<sext -2 -1
  d <a4 -1 $x
  m sIS
  ```
  </details>

<a id="senumE_succ"></a>
- 76. senumE_succ:(∃f:enum(f,λ,A))
  条件: ord(λ) , (Vμ:((μ∈λ)→(∃f:enum(f,μ,A)))) , succ_ord(λ)
  <details>
  <summary><b>证明过程</b></summary>

  ```
  hyp ord(λ)
  hyp (Vμ:((μ@λ)>(Ef:enum(f,μ,A))))
  hyp succ_ord(λ)
  d :ssucc_ord,<<.<>1 2 μ
  d <a6 0 μ
  d <a6 1 μ
  d v<a6 -2 f
  d v<a1 -1 (μ@λ)&(λ=S(μ))
  d v.i μ (μ@λ)&(λ=S(μ))
  d vc<a6 -1 f
  d vv:dvenum,.Ve μ f
  d v<a1 -1 (μ@λ)&(λ=S(μ))
  d vcv:v<a4,<a4 -1 fU{(λ,A)} λ
  d vcv<a1 -1 enum(f,μ,A)
  d vcv:v<a4,<a4 -3 f μ
  d vcv<a1 -1 enum(f,μ,A)
  d vv.i μ f enum(f,μ,A)
  d v<a1 -1 (μ@λ)&(λ=S(μ))
  d vcvc<<.<>1 -3 -1
  d vcvc:sfuncon:.&1,<<.<>1 -1
  d vcv<a1 -11 enum(f,μ,A)
  d vcvc:.&2::.&2,.=s,.=t -2 -1
  d vv.areg μ f
  d v<a1 -1 (μ@λ)&(λ=S(μ))
  d vcv<a4 -1 {λ}
  d vcv:#:::d{.}:a7,<<.<>2,s=n{},mp -1
  d vcv::v:d{.}:.<>i,.<>r&,.<>rE,<<.<>1 -1
  d vcv:v:a8,.&m2,.Emp -1 0
  d vcv.Ee -1
  d vcv<a1 -1 enum(f,μ,A)
  d vcvc:.=s:::sdom_pair,.=s,<<a8,<<a8 -9 -1 λ A 0 1
  d vcvc:.&1:sisfunc_pair,<<<sisfuncU -12 -1
  d vvsdomU μ f f {(λ,A)}
  d v<a1 -1 (μ@λ)&(λ=S(μ))
  d vcv:sdom_pair,<<a8 -1 λ A 0
  d vcv<a1 -1 enum(f,μ,A)
  d vcvc:.&2,<<a8 -17 -1 0
  d vcvc::.&2,.=s,<<a8 -17 -1 0
  d vcvc:#::dS,.=s,.=t -1
  d vcvc:sfuncon:.&,<<.<>2 -8 -1
  d vvv>:d|:::d|::dU:::a7:dS,.=r@,<<.<>1,<<.<>1,<<.<>1::d{.},<.<>1,.t,<<.<>2 μ f z z λ
  d v<a1 -1 (μ@λ)&(λ=S(μ))
  d vcv<a1 -1 enum(f,μ,A)
  d vcvcu::a7,.=r@,<.<>2 -22 z z
  d vcvc<a6 -14 z
  d vcvc:#:<a6,v:#::.&1:sisfunc_pair,<<<sapplyU1,.t -2 -26 -1
  d vvvsdom_restr μ f z f z
  d v<a1 -1 (μ@λ)&(λ=S(μ))
  d vcv<a1 -1 enum(f,μ,A)
  d vcvc<<a8 -28 -1 0
  d vcvu:csIs:<sord@I,c.=t -43 z z
  d vcv<a1 -1 enum(f,μ,A)
  d vcvcv:.=s,<<a8 -3 -1 0
  d vcvcu::sisfunc:.&1,<<.<>1,<:>>:sisfunc::<sisrel_restr:<soneval_restr,.&,<<.<>2,.&m2 -34 z z
  d vcvcv:simage:<srange{|@},.=t -1 P
  d vcvcv:#:<a1,c<<a8 -3 -1 0
  d vv:d<:s<S,<<.<>1 μ f z λ
  d v<a1 -1 (μ@λ)&(λ=S(μ))
  d vcv:<a6,v<<:>>:#::<sordS,<sord@I,.t,.cs -51 -1
  d vcv<a1 -1 enum(f,μ,A)
  d vvvsdom_restr μ f z fU{(λ,A)} z
  d v<a1 -1 (μ@λ)&(λ=S(μ))
  d vcv<a1 -1 enum(f,μ,A)
  d vcvc<<a8 -25 -1 0
  d vcvcv:#:sIs,.=t -1
  d vcvcv:#:<a1,c<<a8 -6 -1 0
  d vcvcu::sisfunc:#,<<.<>1,<:>>:sisfunc::<sisrel_restr:<soneval_restr,.&,<<.<>2,.&m2 -35 z z
  d vcvcv:simage:<srange{|@},.=t -1 P
  d vcvcv:#:<a1,c<<a8 -3 -1 0
  d vcvu>u<:::sord,<<.<>1,.&1,<strans@t -62 P z #1 #2 z P
  d vcvvc:#::d<:s<S,<<.<>1,v.t -1
  d vcv<a1 -1 enum(f,μ,A)
  d vcvc:.=s,<<a8 -34 -1 0
  d vcvcvcv::#:.i,c.&,c:::a7:sdom_restr,.=r@:dI,.<>t,<<.<>2 -1
  d vcvc:#:<a6,v:#:<a1,c:#:<a6,v:#:<sapply_restr,.t -1 -43
  d vcv<a1 -6 enum(f,μ,A)
  d vcvc:.=s,<<a8 -55 -1 -1
  d vcvc:<a6,<a6 -47 z P
  d vcvc:#:<a6,v:#:<a1:<a1,c:#:<a6,v:#::.&1:sisfunc_pair,<<<sapplyU1,.t -2 -59 -1
  d vcvcvcv::#:.i,c.&,c:::a7:sdom_restr,.=r@:dI,.<>t,<<.<>2 -3
  d vcvc:#::.&1,<a6,v:#:<a1,c:#:<a6,v:#:<sapply_restr,.t -1 -61
  d vcvcvcvc:#:.=s,.=t -3 -1
  d vcvcvcvc.=t -8 -1
  d vcvcvcs{|@}= -1
  d vcvcvc.=t -16 -1
  d vcvcvc:#:.=s,.=t -30 -1
  d vcvc::.&2,.=s:.&2,<<a8 -66 -68 0
  d vcvcvc<<a8 -2 -1 0
  d vcvcvc:.=s,<<a8 -43 -1 0
  d vv:dU:::d{.}:a7,<<.<>2,.|2,<<.<>2 μ f (λ,A) f
  d v<a1 -1 (μ@λ)&(λ=S(μ))
  d vcv<a1 -1 enum(f,μ,A)
  d vcvc<<sapply_pair@ -61 -1
  d vvsdom_restr μ f f λ
  d v<a1 -1 (μ@λ)&(λ=S(μ))
  d vcv<a1 -1 enum(f,μ,A)
  d vcvc<<a8 -75 -1 0
  d vcvc:#:sIi,.=t -1
  d vcvc::sisfunc:.&1,<<.<>1,<:>>:sisfunc::<sisrel_restr:<soneval_restr,.&,<<.<>2,.&m2 -79 λ
  d vcvc:simage:<srange{|@},.=t -1 P
  d vcvc<<a8 -3 -1 0
  d vcvcu::a7,.=r@,<.<>2 -80 P P
  d vcvcv:#:.i,c:.&,:::a7:sdom_restr,.=r@:dI,.<>t,<<.<>2 -1
  d vcvc:#::.&1,<a6,v:#:<sapply_restr,.t -1 -84
  d vcvc<a6 -74 P
  d vcvc:#:<a6,v:#::.&1:sisfunc_pair,<<<sapplyU1,.t -4 -86 -1
  d vcvcvc:#:.=s,.=t -3 -1
  d vv:d<:s<S,<<.<>1 μ f P λ
  d v<a1 -1 (μ@λ)&(λ=S(μ))
  d vcv<a1 -1 enum(f,μ,A)
  d vcvc:.=s,<<a8 -72 -1 0
  d vcvcv:#:.i,c:.&,:::a7:sdom_restr,.=r@:dI,.<>t,<<.<>2 -1
  d vcvc:#:<a6,v:#:<sapply_restr,.t -1 -81
  d vcvcvc:#:.=s,.=t -7 -1
  d vcvcs{|@}= -1
  d vcvc.=t -15 -1
  d vvsdom_restr μ f fU{(λ,A)} λ
  d v<a1 -1 (μ@λ)&(λ=S(μ))
  d vcv<a1 -1 enum(f,μ,A)
  d vcvc<<a8 -81 -1 0
  d vcv<a1 -113 enum(f,μ,A)
  d vcvc:#::sIs::<sordS:::a7:dS,.=r@::dU:::d{.}:a7,<<.<>2,.|2,<<.<>2,<<.<>2,<<sord@I,.=t,.=t -2 -1
  d vcvc::sisfunc:#,<<.<>1,<:>>:sisfunc::<sisrel_restr:<soneval_restr,.&,<<.<>2,.&m2 -91 λ
  d vcvc:simage:<srange{|@},.=t -1 P
  d vcvc<<a8 -3 -1 0
  d vcvc:#:.=s,.=t -10 -1
  d vcvc<a8 -1 (A\image(f,λ))={} 0
  d vcvcc:<.ni,.>FU -1 apply(fU{(λ,A)},λ)=choice(A\image(fU{(λ,A)},λ))
  d vcvc:<a1,c:<a1,.& -36 -1 (A\image(fU{(λ,A)},λ))={}
  d vcvccu<::>.=s:a8,.t,.cs -1 z z λ 0
  d vcvccv:a8,cmp -1 1
  d vcvccv:a8,cmp -1 -2
  d vcvccv:a8,cmp -1 2
  d vcvccv:a8,cmp -1 -3
  d vcvccv:a8,cmp -1 3
  d vcvc:<a1,cv.|m -47 -1
  d vcvc:<a1,cv.t -94 -1
  d vcvc:<a1:<a1,c:#:.&,<<.<>2 -124 -98 -1
  d vv.Erp μ f enum(f,λ,A) f fU{(λ,A)}
  d v<a1 -1 (μ@λ)&(λ=S(μ))
  d vcv<a1 -1 enum(f,μ,A)
  d vcvc.t -4 -1
  d vcv:v<a4,<a4 -131 fU{(λ,choice(A\image(f,λ)))} λ
  d vcv<a1 -1 enum(f,μ,A)
  d vcvc:.&2:sn@self,<<a8 -125 dom(f) 1
  d vcvc:.&1,<<sfunconS -127 -1 choice(A\image(f,λ))
  d vcvc::.&2,.=s,<<a8 -126 -1 0
  d vcvc:.=s:::sdom_pair,.=s,<<a8,<<a8 -126 -118 λ choice(A\image(f,λ)) 0 1
  d vcvc<a6 -1 z
  d vcvc:#:<a6,v:#::.&1:sisfunc_pair,<<<sapplyU1,.t -106 -130 -1
  d vcvc::::sfuncon,<<.<>1,.&2,.=s,<<a8 -4 -79 0
  d vcvcvcv::#:.i,c.&,c:::a7:sdom_restr,.=r@:dI,.<>t,<<.<>2 -1
  d vcvc::sfuncon,<<.<>1,.&1 -6
  d vcvc:#:<a6,v:#:<a1,c:#:<a6,v:#:<sapply_restr,.t -2 -1
  d vcvc:<a6,<a6 -7 z P
  d vcvc:#:<a6,v:#:<a1:<a1,c:#:<a6,v:#::.&1:sisfunc_pair,<<<sapplyU1,.t -79 -136 -1
  d vcvcvcvc.=t -3 -1
  d vcvcvcvc:#:.=s,.=t -77 -1
  d vcvcvcs{|@}= -1
  d vcvcvc.=t -104 -1
  d vvvsdom_restr μ f z fU{(λ,choice(A\image(f,λ)))} z
  d v<a1 -1 (μ@λ)&(λ=S(μ))
  d vcv<a1 -1 enum(f,μ,A)
  d vcvc:::sfuncon,<<.<>1,.&2,<<a8 -17 -1 0
  d vcvcv:#:sIs,.=t -1
  d vcvcv:#:<a1,c<<a8 -106 -1 0
  d vcvcu::sisfunc:#,<<.<>1,<:>>:sisfunc::<sisrel_restr:<soneval_restr,.&,<<.<>2,.&m2 -14 z z
  d vcvcv:simage:<srange{|@},.=t -1 P
  d vcvcv:#:<a1,c<<a8 -3 -1 0
  d vcvcvc:#:.=s,.=t -10 -1
  d vcvcvc<<a8 -1 -84 0
  d vcvcvc:.=s,<<a8 -22 -1 0
  d vvsdom_restr μ f fU{(λ,choice(A\image(f,λ)))} λ
  d v<a1 -1 (μ@λ)&(λ=S(μ))
  d vcv<a1 -1 enum(f,μ,A)
  d vcvc:::sfuncon,<<.<>1,.&2,<<a8 -29 -1 0
  d vcvc:#::sIs:sIS,.=t,.=t -1
  d vcvc::sisfunc:#,<<.<>1,<:>>:sisfunc::<sisrel_restr:<soneval_restr,.&,<<.<>2,.&m2 -25 λ
  d vcvc:simage:<srange{|@},.=t -1 P
  d vcvc<<a8 -3 -1 0
  d vcvc::::sfuncon,<<.<>1,.&2,.=s,<<a8 -34 -71 0
  d vcvcv:#:.i,c:.&,:::a7:sdom_restr,.=r@:dI,.<>t,<<.<>2 -1
  d vcvc:#:<a6,v:#:<sapply_restr,.t -1 -30
  d vcvcu<a4 -34 P P
  d vcvcvc.=t -2 -1
  d vcvcvc:#:.=s,.=t -1 -82
  d vcvcs{|@}= -1
  d vcvc.=t -8 -1
  d vcvc:#:.=s,.=t -1 -88
  d vcvc.=s -1
  d vcvc<a8 -1 ~((A\image(f,λ))={}) 0
  d vcvcc.>FU -1 apply(fU{(λ,choice(A\image(f,λ)))},λ)=A
  d vv:dU:::d{.}:a7,<<.<>2,.|2,<<.<>2 μ f (λ,choice(A\image(f,λ))) f
  d v<a1 -1 (μ@λ)&(λ=S(μ))
  d vcv<a1 -1 enum(f,μ,A)
  d vcvc<<sapply_pair@ -43 -1
  d vcvc:#:<a1,c:#:<a1,.& -5 -1 ~((A\image(f,λ))={})
  d vcvc<<a8 -8 -1 -1
  d vcvc<<a8 -9 -1 -3
  d vcvccu<::>.=s:a8,.t,.cs -1 z z λ 3
  d vcvccv::>.=s:a8,.t,cmp -1 5
  d vcvccv::>.=s:a8,.t,cmp -1 -1
  d vcvccv::>.=s:a8,.t,cmp -1 -3
  d vcvccv::>.=s:a8,.t,cmp -1 -5
  d vcvc:<a1,cv.|m -33 -1
  d vcvc:<a1,cv.t -163 -1
  d vcvc:<a1:<a1,c:#:.&,<<.<>2 -63 -60 -1
  d vv.Erp μ f enum(f,λ,A) f fU{(λ,choice(A\image(f,λ)))}
  d v<a1 -1 (μ@λ)&(λ=S(μ))
  d vcv<a1 -1 enum(f,μ,A)
  d vcvc.t -4 -1
  d vcvc:#:#::d|:.i,<<.<>2,<.|m -70 -1
  d v<a1 -207 (μ@λ)&(λ=S(μ))
  d vc:.Ve:.&1,mp -1 -205
  d vc:.Emp,.Ee -3 -1
  d :.Emp,.Ee -1 -212
  m senumE_succ
  ```
  </details>

<a id="s&lt;I"></a>
- 77. s<I:(\$x<\$a)→((\$x<\$b)→(\$x<(\$aI\$b)))
  <details>
  <summary><b>证明过程</b></summary>

  ```
  d vvv.i x a b x<a
  d vvvc:d<,<<.<>1 -1 f
  d vvvc<a1 -1 x<b
  d vvv.i x a b x<b
  d vvvc:d<,<<.<>1 -1 f
  d vvv<a1 -1 x<a
  d vvvccvc:dI:.&,<<.<>2 -4 -1
  d vvvcc:d<,<<.<>2 -1
  d u<a4 -1 #x #x
  d vu<a4 -1 #a #a
  d vv<a4 -1 $b
  d v<a4 -1 $a
  d <a4 -1 $x
  m s<I
  ```
  </details>

<a id="stransI"></a>
- 78. stransI:trans(\$α)→(trans(\$β)→trans(\$αI\$β))
  <details>
  <summary><b>证明过程</b></summary>

  ```
  d vvv:dI,<.<>1 α β γ γ α β
  d vvvc.&1 -1
  d vv<a1 -1 trans(α)
  d vv.i α β trans(α)
  d vvc:#::strans,<<.<>1,v.t -2 -1
  d vvc<a1 -1 trans(β)
  d vvvc.&2 -6
  d vv<a1 -1 trans(β)
  d vv.i α β trans(β)
  d vvc:#::strans,<<.<>1,v.t -2 -1
  d vv<a1 -1 trans(α)
  d vvccvc<<s<I -6 -1
  d vvcc:strans,<<.<>2 -1
  d u<a4 -1 # #
  d v<a4 -1 $β
  d <a4 -1 $α
  m stransI
  ```
  </details>

<a id="sordI"></a>
- 79. sordI:ord(\$α)→(ord(\$β)→ord(\$αI\$β))
  <details>
  <summary><b>证明过程</b></summary>

  ```
  d vv.i α β ord(α)
  d vvc:sord,<<.<>1 -1 x y
  d vvc<a1 -1 ord(β)
  d vv.i α β ord(β)
  d vvc:sord,<<.<>1 -1 x y
  d vv<a1 -1 ord(α)
  d vvcc:.&1:.&1,<<stransI -4 -1
  d vvvv>.&1 α β x y x@(αIβ) y@(αIβ)
  d vvvvc:dI,<<.<>1 -1
  d vvvv>.&2 α β x y x@(αIβ) y@(αIβ)
  d vvvvc:dI,<<.<>1 -1
  d vvvvc:.&1:.&1,.& -3 -1
  d vv<a1 -1 ord(α)
  d vvc:#:.&2,vv.t -1 -12
  d vvc<a1 -1 ord(β)
  d vvcc:sord:.&,<<.<>2 -9 -1
  d u<a4 -1 # #
  d v<a4 -1 $β
  d <a4 -1 $α
  m sordI
  ```
  </details>

<a id="s&lt;I&lt;&gt;"></a>
- 80. s<I<>:((\$x<\$a)∧(\$x<\$b))↔(\$x<(\$aI\$b))
  <details>
  <summary><b>证明过程</b></summary>

  ```
  d .i $x<($aI$b)
  d c:d<,<<.<>1 -1 #
  d cvc:dI,<<.<>1 -1
  d cvc.&1 -1
  d c:d<,<<.<>2 -1
  d cvc.&2 -3
  d c:d<,<<.<>2 -1
  d c.& -3 -1
  d ::s<I,.&m2,.<> -1
  m s<I<>
  ```
  </details>

<a id="sord&lt;@|="></a>
- 81. sord<@|=:ord(\$α)→(ord(\$β)→((\$α<\$β)↔((\$α∈\$β)|(\$α=\$β))))
  <details>
  <summary><b>证明过程</b></summary>

  ```
  d vvv.i α β δ (δ@(β\α))&((δI(β\α))={})
  d vv<a1 -1 ord(β)
  d vv.i α β ord(β)
  d vvc<a6 -1 δ
  d vvcv<a1 -1 (δ@(β\α))&((δI(β\α))={})
  d vvvc:::a7:d\,.=r@:d{@|},.<>t:.&1,<<.<>1 -5
  d vv<a1 -1 ord(β)
  d vvcvc:#:.&1,<::strans:::sord,<<.<>1,.&1,<<.<>1,.Ve -3 -1 #1 #2
  d vvcvc:d<,<<.<>1 -1 γ
  d vvcvcvc>:::a7:d\,.=r@:d{@|},.<>t:.&,<<.<>2 -1 α
  d vvcvc:va1,vcc.& -1
  d vvcvcvcc:dI,<<.<>2 -1
  d vvcvc:.&2,<<a8 -11 -1 0
  d vvcvcvc:c:#::d{},<a4,.m,<.mn -1
  d vvc<a1 -1 α<β
  d vv<a1 -1 ord(α)
  d vv.i α β α<β
  d vvc<a6 -1 δ
  d vvcv:d<,<<.<>1 -1 γ
  d vvcv<a1 -1 (δ@(β\α))&((δI(β\α))={})
  d vv<a1 -1 ord(β)
  d vvcv:::sord,<<.<>1,.&2,.Ve -18 δ γ
  d vvcv<a1 -1 (δ@(β\α))&((δI(β\α))={})
  d vvcvc:#::.&1,<a6,v<.&m1 -1 -17
  d vvc<a1 -1 α<β
  d vvccvcv.t -5 -1
  d vvvv:>:.=s,<a8,.cs α β δ γ γ@α δ γ 0
  d vvv<a1 -1 (δ@(β\α))&((δI(β\α))={})
  d vvvc:#::<a6,v:<a1,<a1,vcc:#:.&2,.m -1 -23 ~(δ=γ)
  d vvvcvc:<.a30,<.mn -1
  d vv<a1 -1 α<β
  d vv<a1 -1 ord(β)
  d vvccvcvc<:d|:.|s,<<.<>1 -7 -1
  d vv<a1 -1 ord(α)
  d vv.i α β ord(α)
  d vvc<a6 -1 δ
  d vvcvu::strans:::sord,<<.<>1,.&1,<<.<>1,.Ve -1 γ γ #1 #2
  d vvcvvc::d<,<<.<>1,.Ve -1 δ
  d vvcv<a1 -1 (δ@(β\α))&((δI(β\α))={})
  d vv<a1 -34 ord(α)
  d vvcvc:#::<a6,v:<a1,<a1,vcc:#:.&2,.m -2 -1 ~(δ@γ)
  d vvcvcvc:<.a30,<.mn -1
  d vvc<a1 -1 α<β
  d vvc<a1 -1 ord(β)
  d vvcccvcvc<:d|,<<.<>1 -11 -1
  d vvcccvcv.<> -30 -1
  d vvcccvc<sext -1
  d vv<a1 -42 α<β
  d vv<a1 -1 ord(β)
  d vv<a1 -1 ord(α)
  d vvcccvc:#:.&1,<<a8 -4 -1 0
  d vvcccvc.|1 -1 α=β
  d vvccc<a1 -1 ~(α=β)
  d vv.areg α β
  d vv<a4 -1 β\α
  d vv<a1 -1 ~(α=β)
  d vv<a1 -1 α<β
  d vvc<a1 -41 (β\α)={}
  d vv.i α β (β\α)={}
  d vvc<a6 -1 x
  d vv<a1 -1 α<β
  d vvcc::#::d<:v>:>::#::::a7:d\,.=r@:d{@|},.<>t:.&,<<.<>2,::a7,.=r@,<<.<>1,:#::d{},<a4,.m,<.mn,<<.<>2,.&,<s=< -4 -1
  d vvc<a1 -1 ~(α=β)
  d vv.i α β ~(α=β)
  d vvc<a1 -1 (β\α)={}
  d vv<a1 -1 α<β
  d vvccc.m -4 -1 ~((β\α)={})
  d vvcc:<.a30,<.mn -1
  d vvccmp -12 -1
  d vvcc.Ecn -1 δ
  d vv<a1 -1 ord(β)
  d vv<a1 -1 ord(α)
  d vvcccc:.Emp,.Ee -20 -1
  d vvccc:>.|2:#::d|:.i,<<.<>2,<.|m -1
  d vvc::strans:::sord,<<.<>1,.&1,<<.<>1,.Ve -72 α #1 #2
  d vv>:#:s<i,<<a8 α β α β α -1
  d vv<a1 -1 ord(β)
  d vvc.|m -3 -1
  d vv<a1 -1 ord(α)
  d vvcc.<> -6 -1
  d u<a4 -1 # #
  d v<a4 -1 $β
  d <a4 -1 $α
  m sord<@|=
  ```
  </details>

<a id="sordtri"></a>
- 82. sordtri:ord(\$α)→(ord(\$β)→(((\$α∈\$β)|(\$α=\$β))|(\$β∈\$α)))
  <details>
  <summary><b>证明过程</b></summary>

  ```
  d vv.i α β ord(α)
  d vvc<a1 -1 ord(β)
  d vv.i α β ord(β)
  d vv<a1 -1 ord(α)
  d vvcc<<sordI -3 -1
  d vv:s<I<>:s<i,<<.<>2 α β α β
  d vv<a1 -1 ord(β)
  d vv<a1 -1 ord(α)
  d vvcc:<<sord<@|=:.&1,<<.<>1 -4 -7 -1
  d vv>::>::dI:.&,<<.<>2:sn@self,.m,<.a30,<.mn α β α β
  d vv<.a32 -1
  d vv<a1 -1 ord(β)
  d vv<a1 -1 ord(α)
  d vvcc:<a1,c<:d|,<<.<>1 -5 -1
  d vv:.&2,<:a8,.cs -9 αIβ α 0
  d vv<a1 -1 ord(β)
  d vv<a1 -1 ord(α)
  d vvcc.t -4 -1
  d vvcc:<a1:<a1,c:<<sord<@|=,<<.<>1 -17 -15 -1
  d vvccc.|1 -1 β@α
  d vv:.&1,<:a8,.cs -15 αIβ β 0
  d vv<a1 -1 ord(β)
  d vv<a1 -1 ord(α)
  d vvcc:<a1:<a1,c:<<sord<@|=,<<.<>1 -20 -22 -1
  d vvcc:#::>.|1:>:.=s,.|2,.|m,.t -1
  d vvccc.|1 -1 α@β
  d vvcc:#:::>.|2:>:.|2,.|1,.|m:>:.|1,.|1,.|m,.t -1
  d vvcc:<<sord<@|=:.&2,<<.<>1 -23 -24 -20
  d vvcc<.|m -9 -2 -1
  d u<a4 -1 # #
  d v<a4 -1 $β
  d <a4 -1 $α
  m sordtri
  ```
  </details>

<a id="sordind_on"></a>
- 83. sordind_on:(Vα:(ord(α)→((Vλ:((λ∈α)→((Vμ:((μ∈λ)→#rp(#nf(\$0,α,λ,μ),#nf(\$1,α,λ,μ),μ)))→#rp(#nf(\$0,α,λ,μ),#nf(\$1,α,λ,μ),λ))))→(Vλ:((λ∈α)→#rp(#nf(\$0,α,λ,μ),#nf(\$1,α,λ,μ),λ))))))
  <details>
  <summary><b>证明过程</b></summary>

  ```
  d vcsordind α ord(α) ($1@α)>#nf(#nf($0,α),α) #nf($1,α,λ,μ)
  d v>u<sord@ord α α λ λ
  d v>u<sordtri α α λ λ
  d v:>v:.cs,<a1,<a1 α ord(α) λ λ@α (Vμ:((μ@λ)>((μ@α)>#rp(#nf(#nf(#nf($0,α),α),λ,μ),#nf($1,α,λ,μ),μ)))) #rp(#nf(#nf(#nf($0,α),α),λ,μ),#nf($1,α,λ,μ),λ) ord(λ)
  d v>u>u<:::sord,<<.<>1,.&1,<strans@t α α μ λ #1 #2 λ μ
  d vcvcv<:>>cmp,.cs -1 #rp(#nf(#nf(#nf($0,α),α),λ,μ),#nf($1,α,λ,μ),μ)
  d vcvc:<a5,>.t -1 #rp(#nf(#nf(#nf($0,α),α),λ,μ),#nf($1,α,λ,μ),λ)
  d vc::v<a2,<a5,.t -1 -4
  d vc.t -1 -8
  d vc:#:<a1,cv:.cs,cmp -1 -8
  m sordind_on
  ```
  </details>

<a id="s=r()"></a>
- 84. s=r():(\$a1,\$b1)=(\$a2,\$b2)
  条件: \$a1=\$a2 , \$b1=\$b2
  <details>
  <summary><b>证明过程</b></summary>

  ```
  hyp $a1=$a2
  hyp $b1=$b2
  d <a8 0 ($a1,$b1)=($a1,$b1) 1
  d <a8 1 ($a2,$b1)=($a2,$b1) -1
  d a7 ($a1,$b1)
  d a7 ($a2,$b1)
  d mp -4 -2
  d mp -4 -2
  d .=s -2
  d .=t -1 -2
  m s=r()
  ```
  </details>

<a id="sfnext"></a>
- 85. sfnext:(((isfunc(#nf(\$f,\$x))∧isfunc(#nf(\$g,\$x)))∧(dom(#nf(\$f,\$x))=dom(#nf(\$g,\$x))))∧(∀\$x:((\$x∈dom(#nf(\$f,\$x)))→(apply(#nf(\$f,\$x),\$x)=apply(#nf(\$g,\$x),\$x)))))→(#nf(\$f,\$x)=#nf(\$g,\$x))
  <details>
  <summary><b>证明过程</b></summary>

  ```
  d vv.i f g ((isfunc(f)&isfunc(g))&(dom(f)=dom(g)))&(Vx:((x@dom(f))>(apply(f,x)=apply(g,x))))
  d vvc<a6 -1 p
  d vvcv::.&1,.&1,.&1 -1
  d vvcv:sisfunc,<<.<>1 -1
  d vvcv<a1 -1 p@f
  d vvv.i f g p p@f
  d vv<a1 -1 ((isfunc(f)&isfunc(g))&(dom(f)=dom(g)))&(Vx:((x@dom(f))>(apply(f,x)=apply(g,x))))
  d vvcvc<::sisrel:.&1,<<.<>1,.Ve -3 -1
  d vvcvc::sispair,<<.<>1,<d()pr -1 #1 #2
  d vvcv:.&2,<a4 -8 Pr1(p)
  d vvcv<a1 -1 p@f
  d vvcvc::a7::.&1,<sisrel_torel=,.=r@,<<.<>2 -7 -5
  d vvcvc<storel_Pr1 -1
  d vvcvcmp -3 -1
  d vvcv<a1 -12 p@f
  d vvcvc::#:a7,.=r@,<<.<>1 -7 -9
  d vvcvc<<sapply_pair@ -2 -1
  d vvcvc:.=s,.=t -4 -1
  d vvcv<a1 -17 p@f
  d vvcvc::a7::.&1,.&2,.=r@,<<.<>1 -1 -7
  d vvcvc<sapply -1
  d vvcvc::#:a7,.=r@::::a7,s=r():a7,.=r@,<<.<>1,<<.<>2 -13 -4 -1
  d vvcv::.&1,.&1,.&2 -21
  d vvcv:sisfunc,<<.<>1 -1
  d vvcv<a1 -1 p@g
  d vvv.i f g p p@g
  d vv<a1 -1 ((isfunc(f)&isfunc(g))&(dom(f)=dom(g)))&(Vx:((x@dom(f))>(apply(f,x)=apply(g,x))))
  d vvcvc<::sisrel:.&1,<<.<>1,.Ve -3 -1
  d vvcvc::sispair,<<.<>1,<d()pr -1 #1 #2
  d vvcv:.&2,<a4 -28 Pr1(p)
  d vvcv<a1 -1 p@g
  d vvcv<a1 -30 p@g
  d vvcvc::a7::.&1,<sisrel_torel=,.=r@,<<.<>2 -8 -6
  d vvcvc<storel_Pr1 -1
  d vvcvc::a7::.&1,.&2,.=r@,<<.<>2 -3 -1
  d vvcvcmp -5 -1
  d vvcv<a1 -14 p@g
  d vvcvc::#:a7,.=r@,<<.<>1 -9 -11
  d vvcvc<<sapply_pair@ -2 -1
  d vvcvc.=t -4 -1
  d vvcvc<sapply -6
  d vvcvc::#:a7,.=r@::::a7,s=r():a7,.=r@,<<.<>1,<<.<>2 -13 -2 -1
  d vvcv.<> -21 -1
  d vvc<sext -1
  d u<a4 -1 #f #f
  d vu<a4 -1 #g #g
  d vv:::.<>i:.Vcn<>,.<>r&:.<>i,.<>r>,<<.<>1 -1 #x
  d vv:::.<>i:.Vcn<>,.<>r&:.<>i,.<>r>,<<.<>1 -1 $x
  d v<a4 -1 #nf($g,$x)
  d <a4 -1 #nf($f,$x)
  m sfnext
  ```
  </details>

<a id="senum="></a>
- 86. senum=:f₁=f₂
  条件: ord(x) , enum(f₁,x,A) , enum(f₂,x,A)
  <details>
  <summary><b>证明过程</b></summary>

  ```
  hyp ord(x)
  hyp enum(f₁,x,A)
  hyp enum(f₂,x,A)
  d sordind_on apply(f₁,#)=apply(f₂,#) #
  d <a4 -1 S(x)
  d :#:<sordS,mp -1 0
  d <a6 0 λ
  d <a6 1 λ
  d <a6 2 λ
  d v::dvenum,.Ve,.Ve λ
  d v<a4 -1 f₁
  d v<<.<>1 -1 -4
  d v:.&2,<a4 -1 λ
  d v<a1 -1 λ@S(x)
  d v.i λ λ@S(x)
  d vcmp -2 -1
  d vc.&1 -1
  d vc<a1 -1 (Vμ:((μ@λ)>(apply(f₁,μ)=apply(f₂,μ))))
  d v:::sfuncon:.&1,<<.<>1,.&2:sdom_restr,<<a8 -7 f₁ λ 0
  d v<a1 -1 λ@S(x)
  d v<a1 -14 λ@S(x)
  d vc:#::sIs::<sordS,<<sord@I,.=t,.=t -2 -1 -7
  d v::sisfunc:::sfuncon:.&1,<<.<>1,.&1,<<.<>1,<:>>:sisfunc::<sisrel_restr:<soneval_restr,.&,<<.<>2,.&m2 -11 λ
  d v:simage:<srange{|@},.=t -1 μ
  d v<a1 -1 λ@S(x)
  d vc<<a8 -4 -1 0
  d vc<a1 -1 (Vμ:((μ@λ)>(apply(f₁,μ)=apply(f₂,μ))))
  d v<a1 -16 λ@S(x)
  d vcu:::sord:<sordS,<<.<>1,.&1,<<strans@t -8 -14 μ #1 #2 μ
  d vc::::sfuncon:.&1,<<.<>1,.&2,.=s,<<a8 -2 -1 0
  d vcv:#:.i,c:::a7:sdom_restr,.=r@:dI,.<>t:.&,<<.<>2 -1
  d vc:#:<a6,v:#::::sfuncon:.&1,<<.<>1,.&1,<sapply_restr,.t -1 -4
  d vc<a1 -1 (Vμ:((μ@λ)>(apply(f₁,μ)=apply(f₂,μ))))
  d v.i λ (Vμ:((μ@λ)>(apply(f₁,μ)=apply(f₂,μ))))
  d v<a1 -1 λ@S(x)
  d v<a4 -26 f₂
  d v<<.<>1 -1 -28
  d v<a1 -1 λ@S(x)
  d vc::::sfuncon:.&1,<<.<>1,.&2,.=s,<<a8 -1 -10 0
  d vcv:#:.i,c:::a7:sdom_restr,.=r@:dI,.<>t:.&,<<.<>2 -1
  d vc:#:<a6,v:#::::sfuncon:.&1,<<.<>1,.&1,<sapply_restr,.t -1 -3
  d vc<a1 -1 (Vμ:((μ@λ)>(apply(f₁,μ)=apply(f₂,μ))))
  d vccvc:.=t:.=s,.=t -10 -8 -1
  d vccs{|@}= -1
  d v:::sfuncon:.&1,<<.<>1,.&2:sdom_restr,<<a8 -8 f₂ λ 0
  d v<a1 -1 λ@S(x)
  d vc:#::sIs::<sordS,<<sord@I,.=t,.=t -1 -26 -32
  d v::sisfunc:::sfuncon:.&1,<<.<>1,.&1,<<.<>1,<:>>:sisfunc::<sisrel_restr:<soneval_restr,.&,<<.<>2,.&m2 -11 λ
  d v:simage:<srange{|@},.=t -1 μ
  d v<a1 -1 λ@S(x)
  d vc<<a8 -4 -1 0
  d vc<a1 -1 (Vμ:((μ@λ)>(apply(f₁,μ)=apply(f₂,μ))))
  d vcc:.=t:.=s,.=t -26 -9 -1
  d vcc<a8 -1 (A\image(f₁,λ))={} 0
  d v:.&2,<a4 -18 λ
  d v<a1 -1 λ@S(x)
  d vcmp -1 -42
  d vc<a1 -1 (Vμ:((μ@λ)>(apply(f₁,μ)=apply(f₂,μ))))
  d vcc:#:.&1,.t -5 -1
  d vccc:#:.=s,.=t -42 -1
  d vc.&2 -45
  d vc<a1 -1 (Vμ:((μ@λ)>(apply(f₁,μ)=apply(f₂,μ))))
  d vcc:.=s:.&2,<<a8 -10 -5 0
  d vccc:#:.=s,.=t -2 -1
  d vcc:#:#::d|:.i,<<.<>2,<.|m -5 -1
  d mp -60 -1
  d :::sfuncon::.Ve,.&1,<<.<>1,.&2::::sfuncon::.Ve,.&1,<<.<>1,.&2,.=s,.=t -55 -30
  d :::sfuncon::.Ve,.&1,<<.<>1,.&1:::sfuncon::.Ve,.&1,<<.<>1,.&1,.& -56 -31
  d ::::sfuncon::.Ve,.&1,<<.<>1,.&2,.=s,<<a8 -57 -3 0
  d ::.&,.&,<sfnext -2 -3 -1
  m senum=
  ```
  </details>

<a id="sarepl@"></a>
- 87. sarepl@:(∀#nf(\$y,\$t,\$x,\$z):((#nf(\$y,\$t,\$x,\$z)∈#nf(\$x,\$t,\$y,\$z))→(∃!#nf(\$z,\$t,\$x,\$y):#nf(\$0,\$t,\$x))))→(∃#nf(\$t,\$x,\$y,\$z):(∀#nf(\$z,\$t,\$x,\$y):((#nf(\$z,\$t,\$x,\$y)∈#nf(\$t,\$x,\$y,\$z))↔(∃#nf(\$y,\$t,\$x,\$z):((#nf(\$y,\$t,\$x,\$z)∈#nf(\$x,\$t,\$y,\$z))∧#nf(\$0,\$t,\$x))))))
  <details>
  <summary><b>证明过程</b></summary>

  ```
  d v.arepl #x #nf($y,$x,$t,$z) #t #nf($z,$x,$y,$t) (#nf($y,$x,$t,$z)@#x)&#nf($0,$x,$t)
  d vc<a4 -1 #x
  d vcev:#::v::>>:.&1::.&2,.&2,.&:.i,cmp::>:>>:.&1::.&1:.&2,.&,.&:.i,cmp:.i,cmp,.<>,.<>rE,.<>t -1
  d <a4 -1 #nf($x,$t,$y,$z)
  d c.Ecn -1 #nf($t,$x,$y,$z)
  d v.Ecn<> #nf($y,$t,$x,$z) #t (V#nf($z,$t,$x,$y):(((#nf($y,$t,$x,$z)@#nf($x,$t,$y,$z))&#nf($0,$t,$x))>(#nf($z,$t,$x,$y)=#t))) #nf($t,$x,$y,$z)
  d ::.<>rV,<.<>2,.t -1 -2
  d :>ve::.Vnf>,<<.<>2,v.&m2,.t -1
  d :>v:.Enf>,<<.<>2,.t -1
  d v:dE!,<.<>1 #nf($y,$t,$x,$z) #nf($z,$t,$x,$y) #nf($t,$x,$y,$z) #nf($0,$t,$x)
  d vc.&2 -1
  d vc:.Vs,v:v:.&m1,.cs,:.Vnf>,<<.<>1 -1
  d vcv>u<:>:.=s,<a8,.cs #nf($y,$t,$x,$z) (E!#nf($z,$t,$x,$y):#nf($0,$t,$x)) #nf($t,$x,$y,$z) #rp(#nf($0,$t,$x),#nf($z,$t,$x,$y),#nf($t,$x,$y,$z)) #nf($z,$t,$x,$y) #nf($z,$t,$x,$y) #nf($t,$x,$y,$z) 0
  d vcvcv.<> -2 -1
  d vc.&1 -5
  d vc.Ecn -1 #nf($t,$x,$y,$z)
  d vc.Emp -3 -1
  d v:.Enf>,<<.<>2 -1
  d v<a1 -1 #nf($y,$t,$x,$z)@#nf($x,$t,$y,$z)
  d vc:.Enf>,<<.<>1 -1
  d vccev<.<>1 -1
  d ::v<a2,<a5,.t -1 -13
  m sarepl@
  ```
  </details>

<a id="s@n="></a>
- 88. s@n=:(\$x∈\$y)→¬(\$x=\$y)
  <details>
  <summary><b>证明过程</b></summary>

  ```
  d vv.i x y ~~(x=y)
  d vv<a1 -1 x@y
  d vv.i x y x@y
  d vvc<a1 -1 ~~(x=y)
  d vvcc:::a7:<.ne,.=r@,<<.<>2:sn@self,.m -3 -1 ~(x=y)
  d vvc<.mn -1
  d u<a4 -1 # #
  d v<a4 -1 $y
  d <a4 -1 $x
  m s@n=
  ```
  </details>

<a id="sord@&lt;&~="></a>
- 89. sord@<&~=:ord(\$α)→(ord(\$β)→((\$α∈\$β)↔((\$α<\$β)∧¬(\$α=\$β))))
  <details>
  <summary><b>证明过程</b></summary>

  ```
  d .i ord($α)
  d c<a1 -1 $α@$β
  d c<a1 -1 ord($β)
  d .i ord($β)
  d c<a1 -1 $α@$β
  d <a1 -1 ord($α)
  d .i $α@$β
  d <a1 -1 ord($β)
  d <a1 -1 ord($α)
  d ccc::<<sord<@|=:.|1,<<.<>2:<s@n=,.& -7 -4 -1 -1
  d c<a1 -10 ($α<$β)&~($α=$β)
  d c<a1 -1 ord($β)
  d c<a1 -9 ($α<$β)&~($α=$β)
  d <a1 -1 ord($α)
  d .i ($α<$β)&~($α=$β)
  d <a1 -1 ord($β)
  d <a1 -1 ord($α)
  d ccc::<<sord<@|=:.&1,<<.<>1:.&2,<:d|:.|s,<<.<>1 -6 -4 -1 -1
  d cc.<> -9 -1
  m sord@<&~=
  ```
  </details>

<a id="s{.}&lt;"></a>
- 90. s{.}<:(\$x∈\$y)→({\$x}<\$y)
  <details>
  <summary><b>证明过程</b></summary>

  ```
  d vvv:d{.},<.<>1 x y a a x
  d vv<a1 -1 x@y
  d vv.i x y x@y
  d vvc:#::<a6,v<a1,vc:.=s,<<a8 -2 -1 0
  d vvc:d<,<<.<>2 -1
  d u<a4 -1 # #
  d v<a4 -1 $y
  d <a4 -1 $x
  m s{.}<
  ```
  </details>

<a id="sord@S&lt;&gt;"></a>
- 91. sord@S<>:ord(\$α)→(ord(\$β)→((\$α∈\$β)↔(S(\$α)∈S(\$β))))
  <details>
  <summary><b>证明过程</b></summary>

  ```
  d .i ord($α)
  d c<sordS -1
  d c<a1 -1 $α@$β
  d c<a1 -1 ord($β)
  d .i ord($β)
  d c<sordS -1
  d c<a1 -1 $α@$β
  d <a1 -1 ord($α)
  d v>:dU:::a7:dS,.=r@,<<.<>1,<<.<>1 # # $α
  d <a1 -1 $α@$β
  d <a1 -1 ord($β)
  d <a1 -1 ord($α)
  d c<a1 -12 $α@$β
  d c<a1 -1 ord($β)
  d c<a1 -10 $α@$β
  d <a1 -1 ord($α)
  d .i $α@$β
  d <a1 -1 ord($β)
  d <a1 -1 ord($α)
  d ccc:<<sord@<&~=,<<.<>1 -6 -4 -1
  d ccc:d<:.&1,<<.<>1 -1 #
  d cccvc::a7:dS,.=r@::dU:.|1,<<.<>2,<<.<>2 -1
  d c:d<:<s{.}<,<<.<>1 -6 #
  d cvc::a7:dS,.=r@::dU:.|1,<<.<>2,<<.<>2 -1
  d <a1 -1 ord($β)
  d <a1 -1 ord($α)
  d cccv:#:.|m,.t -15 -5 -1
  d ccc:d<,<<.<>2 -1
  d ccc:.=Se:.&2,<<.a30 -9
  d ccc:<<sord@<&~=:.&,<<.<>2 -26 -22 -2 -1
  d c:strans:::sord,<<.<>1,.&1,<<.<>1 -26 # #1 #2
  d c<a4 -1 S($α)
  d c:#::d<,<.<>1,.t -1 #
  d cc<a4 -1 $α
  d cc:#:::a7:dS,.=r@::dU:::d{.}:a7,<<.<>2,.|2,<<.<>2,<<.<>2,mp -1
  d c<a1 -1 S($α)@S($β)
  d :::a7:dS,.=r@::dU:::d{.}:a7,<<.<>2,.|2,<<.<>2,<<.<>2,<:a8,.cs S($α) $β $α -1
  d <a1 -1 S($α)@S($β)
  d <a1 -1 ord($β)
  d .i S($α)@S($β)
  d c:d|:::d|::dU:::a7:dS,.=r@,<<.<>1,<<.<>1,<<.<>1::d{.},<.<>1,.t,<<.<>2 -1
  d <a1 -1 ord($β)
  d cc<.|m -7 -4 -1
  d <a1 -1 ord($α)
  d cc.<> -15 -1
  m sord@S<>
  ```
  </details>

<a id="senum_apply="></a>
- 92. senum_apply=:(Vλ:((λ∈S(y))→(apply(f,λ)=apply(g,λ))))
  条件: ((ord(x)∧(y∈x))∧enum(f,x,A))∧enum(g,y,A)
  <details>
  <summary><b>证明过程</b></summary>

  ```
  hyp ((ord(x)&(y@x))&enum(f,x,A))&enum(g,y,A)
  d sordind_on apply(f,#)=apply(g,#) #
  d <a4 -1 S(y)
  d :#:::::.&1,.&1,.&1:::.&1,.&1,.&2,<<sord@ord,<sordS,mp -1 0 0
  d <a6 0 λ
  d v:dvenum,.Ve λ
  d v:.Ve,.Ve -1
  d v:#::.&1,.&2,<<.<>1 -1 -3
  d v:.&2,<a4 -1 λ
  d v<a1 -1 λ@S(y)
  d v<a1 -6 λ@S(y)
  d v:::.&1,.&1,.&1:::.&1,.&1,.&2,<<sord@ord -7 -7
  d v::#:::.&1,.&1,.&1,<<sord@S<>:::.&1,.&1,.&2,<<.<>1 -1 -8 -8
  d v<a1 -1 λ@S(y)
  d v.i λ λ@S(y)
  d vc:::sord::::.&1,.&1,.&1,<sordS,<<.<>1,.&1,<<<strans@t -5 -2 -1 #1 #2
  d vcmp -7 -1
  d vc.&1 -1
  d vc<a1 -1 (Vμ:((μ@λ)>(apply(f,μ)=apply(g,μ))))
  d v:::sfuncon:.&1,<<.<>1,.&2:sdom_restr,<<a8 -12 f λ 0
  d v<a1 -1 λ@S(y)
  d vc:#::sIs:::::.&1,.&1,.&1,<sordS,<<sord@I,.=t,.=t -1 -11 -6
  d v:::sfuncon:.&1,<<.<>1,.&1,::sisfunc,<<.<>1,<:>>:sisfunc::<sisrel_restr:<soneval_restr,.&,<<.<>2,.&m2 -15 λ
  d v<a1 -1 λ@S(y)
  d vc:#::simage:<srange{|@},.=t,<<a8 -3 -1 μ 0
  d vc<a1 -1 (Vμ:((μ@λ)>(apply(f,μ)=apply(g,μ))))
  d v<a1 -19 λ@S(y)
  d vc:d<:<::strans:::sord::::.&1,.&1,.&1,<sordS,<<.<>1,.&1,<<.<>1,.Ve,<<.<>1 -17 -12 μ #1 #2
  d vc::::sfuncon:.&1,<<.<>1,.&2,.=s,<<a8 -2 -1 0
  d vcv:#:.i,c:::a7:sdom_restr,.=r@:dI,.<>t:.&,<<.<>2 -1
  d vc:#:<a6,v:#::::sfuncon:.&1,<<.<>1,.&1,<sapply_restr,.t -1 -4
  d vc<a1 -1 (Vμ:((μ@λ)>(apply(f,μ)=apply(g,μ))))
  d v.i λ (Vμ:((μ@λ)>(apply(f,μ)=apply(g,μ))))
  d v<a1 -1 λ@S(y)
  d v:v<a4,<a4 -29 g y
  d v:#:.&2,<<.<>1 -1 -31
  d v<a1 -1 λ@S(y)
  d v<a1 -26 λ@S(y)
  d vc:d<:<::strans:::sord:<sordS,<<.<>1,.&1,<<.<>1,.Ve,<<.<>1 -1 -24 μ #1 #2
  d vc::::sfuncon:.&1,<<.<>1,.&2,.=s,<<a8 -3 -1 0
  d vcv:#:.i,c:::a7:sdom_restr,.=r@:dI,.<>t:.&,<<.<>2 -1
  d vc:#:<a6,v:#::::sfuncon:.&1,<<.<>1,.&1,<sapply_restr,.t -1 -5
  d vc<a1 -1 (Vμ:((μ@λ)>(apply(f,μ)=apply(g,μ))))
  d vccvc:.=t:.=s,.=t -12 -10 -1
  d vccs{|@}= -1
  d v:::sfuncon:.&1,<<.<>1,.&2:sdom_restr,<<a8 -10 g λ 0
  d v<a1 -1 λ@S(y)
  d vc:#::sIs::<sordS,<<sord@I,.=t,.=t -1 -10 -33
  d v:::sfuncon:.&1,<<.<>1,.&1,::sisfunc,<<.<>1,<:>>:sisfunc::<sisrel_restr:<soneval_restr,.&,<<.<>2,.&m2 -13 λ
  d v<a1 -1 λ@S(y)
  d vc:#::simage:<srange{|@},.=t,<<a8 -3 -1 μ 0
  d vc<a1 -1 (Vμ:((μ@λ)>(apply(f,μ)=apply(g,μ))))
  d vcc:.=t:.=s,.=t -27 -8 -1
  d vcc<a8 -1 (A\image(f,λ))={} 0
  d v:.&2,<a4 -19 λ
  d v<a1 -1 λ@S(y)
  d vcmp -1 -42
  d vc<a1 -1 (Vμ:((μ@λ)>(apply(f,μ)=apply(g,μ))))
  d vcc:#:.&1,.t -5 -1
  d vccc:#:.=s,.=t -41 -1
  d vc.&2 -44
  d vc<a1 -1 (Vμ:((μ@λ)>(apply(f,μ)=apply(g,μ))))
  d vcc<<a8 -10 -1 -1
  d vcc<a8 -11 ~((A\image(f,λ))={}) 0
  d vcc:#:.&2,.t -1 -7
  d vccc:#:.=s,.=t -3 -1
  d vcc:#:#::d|:.i,<<.<>2,<.|m -7 -1
  d mp -64 -1
  m senum_apply=
  ```
  </details>

<a id="sdomUnion{|@}"></a>
- 93. sdomUnion{|@}:dom(Union(\$F))=Union({dom(\$f)|\$f∈\$F})
  <details>
  <summary><b>证明过程</b></summary>

  ```
  d vvvv.Erp F x c f (f@{dom(f)|f@F})&(x@f) f dom(f)
  d vvvv<a1 -1 (f@F)&(c@f)
  d vvv<a1 -1 (c@torel(Union(F)))&(Pr1(c)=x)
  d vvvv.Erp F x c f (g@F)&(dom(g)=dom(f)) g f
  d vvvv<a1 -1 (f@F)&(c@f)
  d vvvv.i F x c f (f@F)&(c@f)
  d vvvvc:#::.&1:a7,.&,mp -2 -1
  d vvvvc:d{|@},<<.<>2 -1
  d vvvvc::a7:s{|@}cn,.=r@,<<.<>1 -1 f
  d vvv<a1 -1 (c@torel(Union(F)))&(Pr1(c)=x)
  d vvv.i F x c (c@torel(Union(F)))&(Pr1(c)=x)
  d vvvc<a6 -1 f
  d vvvcv<a1 -1 (f@F)&(c@f)
  d vvv<a1 -8 (c@torel(Union(F)))&(Pr1(c)=x)
  d vvvcv:::a7:storel,.=r@:d{@|},.<>t:.&1,<<.<>1 -3
  d vvvcv<a1 -1 (f@F)&(c@f)
  d vvvcvc:::a7:storel,.=r@:d{@|},.<>t::.&2:.&2,.&,<<.<>2 -3 -1
  d vvvcvc<storel_Pr1 -1
  d vvvcvc::.&2:a7,.=r@,<<.<>1 -6 -1
  d vvvcvc:#:.&,mp -17 -10 -1
  d vvvcvc:dUnion,<<.<>2 -1
  d vvvc:::a7:storel,.=r@:d{@|},.<>t:.&1,<<.<>1 -11
  d vvvc:dUnion:.&1,<<.<>1 -1 f
  d vvvc:.Emp,.Ee -3 -1
  d vv<a1 -1 x@dom(Union(F))
  d vv.i F x x@dom(Union(F))
  d vvc:::a7:sdom,.=r@:d{|@},.<>t,<<.<>1 -1 c
  d vvc:.Emp,.Ee -3 -1
  d vvvvv.i F x D f c (c@torel(f))&(Pr1(c)=x)
  d vvvv<a1 -1 (f@F)&(dom(f)=D)
  d vvvv.i F x D f (f@F)&(dom(f)=D)
  d vvvvc<a6 -1 c
  d vvvvcv<a1 -1 (c@torel(f))&(Pr1(c)=x)
  d vvvvvc:::a7:storel,.=r@:d{@|},.<>t:.&1,<<.<>1 -5
  d vvvv<a1 -1 (f@F)&(dom(f)=D)
  d vvvvcvc::.&1:.&1,.&,.Ei -3 -1 f
  d vvvvcvc:dUnion,<<.<>2 -1
  d vvvvcvc:::a7:storel,.=r@:d{@|},.<>t::#:.&2,.&,<<.<>2 -1 -3
  d vvvvcvc<storel_Pr1 -1
  d vvvvcvc::.&2:a7,.=r@,<<.<>1 -10 -1
  d vvv<a1 -1 (D@{dom(f)|f@F})&(x@D)
  d vvv<a1 -11 (D@{dom(f)|f@F})&(x@D)
  d vvv.i F x D (D@{dom(f)|f@F})&(x@D)
  d vvvc<a6 -1 f
  d vvvcv<a1 -1 (f@F)&(dom(f)=D)
  d vvvcvc::a7:.&2,.=r@:.&2,<<.<>2 -4 -1
  d vvvcvc:::a7:sdom,.=r@:d{|@},.<>t,<<.<>1 -1 c
  d vvvcvc:.Emp,.Ee -7 -1
  d vvvc:d{|@}:.&1,<<.<>1 -6
  d vvvc:.Emp,.Ee -2 -1
  d vv<a1 -1 x@Union({dom(f)|f@F})
  d vv.i F x x@Union({dom(f)|f@F})
  d vvc:dUnion,<<.<>1 -1 D
  d vvc:.Emp,.Ee -3 -1
  d vv.<> -27 -1
  d v<sext -1
  d u<a4 -1 #F #F
  d v:s{|@}cn,<<a8 -1 f #f #F dom(f) 0
  d v:s{|@}cn,<<a8 -1 #f $f #F dom(#f) 0
  d <a4 -1 $F
  m sdomUnion{|@}
  ```
  </details>

<a id="slim_ord"></a>
- 94. slim_ord:lim_ord(\$α)↔((ord(\$α)∧¬(\$α={}))∧¬succ_ord(\$α))
  <details>
  <summary><b>证明过程</b></summary>

  ```
  d dvlim_ord
  d <a4 -1 $α
  m slim_ord
  ```
  </details>

<a id="ssuccS"></a>
- 95. ssuccS:succ_ord(S(\$α))
  <details>
  <summary><b>证明过程</b></summary>

  ```
  d v.Erp α (β@S(α))&(S(α)=S(β)) β α
  d v:#::::a7:dS,.=r@::dU:::d{.}:a7,<<.<>2,.|2,<<.<>2,<<.<>2:a7,.&,mp -1
  d v:ssucc_ord,<<.<>2 -1
  d <a4 -1 $α
  m ssuccS
  ```
  </details>

<a id="slimS@"></a>
- 96. slimS@:lim_ord(\$α)→((\$β∈\$α)→(S(\$β)∈\$α))
  <details>
  <summary><b>证明过程</b></summary>

  ```
  d vv.i α β lim_ord(α)
  d vvc:slim_ord,<<.<>1 -1
  d vvc<a1 -1 ord(β)
  d vv.i α β ord(β)
  d vvc<sordS -1
  d vv<a1 -1 lim_ord(α)
  d vvcc::.&1,.&1,<<sordtri -4 -1
  d vvcc<a1 -1 β@α
  d vv::::a7:dS,.=r@:dU,.<>t::.<>i:d{.},.<>r|,.<>t,<.<>1 α β α β
  d vv<a1 -1 β@α
  d vv.i α β β@α
  d vvc::>:.&:sn@@self,.m,<.a30,<.mn -1
  d vvc:#:<a1,c<:d|,<<.<>1 -3 -1
  d vvc::<:>>:<::a7,.=r@,<.<>1:sn@self,.m,.cs,<.a30,<.mn -3
  d vvc<<.a30 -2 -1
  d vv<a1 -1 ord(β)
  d vv<a1 -1 lim_ord(α)
  d vvccc<:d|:.|a,<<.<>1 -10 -1
  d vvc:.&2,<:a8,.cs -17 α S(β) 0
  d vvc::c:ssuccS,.m,<.a30,<.mn -1
  d vvc<a1 -1 β@α
  d vvc<a1 -1 ord(β)
  d vvccc<:d|,<<.<>1 -5 -1
  d u<a4 -1 # #
  d v<a4 -1 $β
  d <a4 -1 $α
  d <a1 -1 lim_ord($α)
  d .i lim_ord($α)
  d cmp -2 -1
  d c<a1 -1 $β@$α
  d c:::slim_ord,<<.<>1,.&1,.&1 -3
  d c<a1 -1 $β@$α
  d .i $β@$α
  d <a1 -1 lim_ord($α)
  d cc<<sord@ord -3 -1
  d ccmp -6 -1
  d ccmp -1 -3
  m slimS@
  ```
  </details>

<a id="slim_UnionS"></a>
- 97. slim_UnionS:lim_ord(\$λ)→(\$λ=Union({S(\$γ)|\$γ∈\$λ}))
  <details>
  <summary><b>证明过程</b></summary>

  ```
  d vv.Erp λ x (δ@{S(γ)|γ@λ})&(x@δ) δ S(x)
  d vv<a1 -1 x@λ
  d vv.Erp λ x (γ@λ)&(S(γ)=S(x)) γ x
  d vv<a1 -1 x@λ
  d vv.i λ x x@λ
  d vvc:#::#:a7,.&,mp -2 -1
  d vvc:d{|@},<<.<>2 -1
  d vvc:#::#:::a7:dS,.=r@::dU:::d{.}:a7,<<.<>2,.|2,<<.<>2,<<.<>2,.&,mp -6 -1
  d vvc:dUnion,<<.<>2 -1
  d v<a1 -1 lim_ord(λ)
  d v.i λ lim_ord(λ)
  d vc<a6 -1 x
  d vcv<a6 -1 f
  d vcvv::sord::::slim_ord,<<.<>1,.&1,.&1,<<.<>1,.&1 -1 #1 #2
  d vcvv<a1 -1 (f@{S(γ)|γ@λ})&(x@f)
  d vvvv.i λ x f γ (γ@λ)&(S(γ)=f)
  d v<a1 -1 lim_ord(λ)
  d vcvv<a6 -5 γ
  d vcvvv<a1 -1 (γ@λ)&(S(γ)=f)
  d vcvvvc:#:.&1,<<slimS@ -1 -3
  d vcvvvc::.&2:a7,.=r@,<<.<>1 -4 -1
  d vcvv<a1 -1 (f@{S(γ)|γ@λ})&(x@f)
  d vvv.i λ x f (f@{S(γ)|γ@λ})&(x@f)
  d vvvc:d{|@}:.&1,<<.<>1 -1
  d v<a1 -1 lim_ord(λ)
  d vcvvc:.Emp,.Ee -4 -1
  d v<a1 -4 lim_ord(λ)
  d vcvvc:#:#:.&2,<<<strans@t -13 -2 -1
  d vcv<a1 -1 x@Union({S(γ)|γ@λ})
  d vv.i λ x x@Union({S(γ)|γ@λ})
  d vvc:dUnion,<<.<>1 -1 f
  d v<a1 -1 lim_ord(λ)
  d vcvc:.Emp,.Ee -4 -1
  d vcv.<> -24 -1
  d vc<sext -1
  d u<a4 -1 # #
  d vc:s{|@}cn,<<a8 -1 γ #γ # S(γ) 0
  d vc:s{|@}cn,<<a8 -1 #γ $γ # S(#γ) 0
  d <a4 -1 $λ
  m slim_UnionS
  ```
  </details>

<a id="s&lt;Union"></a>
- 98. s<Union:(\$x∈\$y)→(\$x<Union(\$y))
  <details>
  <summary><b>证明过程</b></summary>

  ```
  d vv.i x y x@y
  d vvc:<a6,v>.& -1 a a@x
  d vvv.Erp x y a (f@y)&(a@f) f x
  d vv<a1 -1 x@y
  d vvcv.t -3 -1
  d vvv:dUnion,<.<>2 x y a f y a
  d vv<a1 -1 x@y
  d vvcv.t -3 -1
  d vvc:d<,<<.<>2 -1
  d u<a4 -1 # #
  d v<a4 -1 $y
  d <a4 -1 $x
  m s<Union
  ```
  </details>

<a id="sapplyU2"></a>
- 99. sapplyU2:isfunc(\$a)→(isfunc(\$b)→(((dom(\$a)Idom(\$b))={})→((\$r∈dom(\$b))→(apply(\$aU\$b,\$r)=apply(\$b,\$r)))))
  <details>
  <summary><b>证明过程</b></summary>

  ```
  d vvv.i r a b isfunc(a)
  d vvvc<a1 -1 (dom(a)Idom(b))={}
  d vvvc<a1 -1 isfunc(b)
  d vvv.i r a b isfunc(b)
  d vvvc<a1 -1 (dom(a)Idom(b))={}
  d vvv<a1 -1 isfunc(a)
  d vvv.i r a b (dom(a)Idom(b))={}
  d vvv<a1 -1 isfunc(b)
  d vvv<a1 -1 isfunc(a)
  d vvvccc::soneval:::sisfunc:<<<sisfuncU,<<.<>1,.&2,<<.<>1,.Ve -7 -4 -1 r p q
  d vvvccc<a4 -1 apply(aUb,r)
  d vvvccc<a4 -1 apply(b,r)
  d vvvccc<a1 -1 r@dom(b)
  d vvv.i r a b r@dom(b)
  d vvvc:dU:.|2,<<.<>2 -1 dom(a)
  d vvvc::a7:sdomU,.=r@,<<.<>2 -1
  d vvvc<sapply -1
  d vvv<a1 -1 (dom(a)Idom(b))={}
  d vvv<a1 -1 isfunc(b)
  d vvv<a1 -1 isfunc(a)
  d vvvc<sapply -7
  d vvvc:dU:.|2,<<.<>2 -1 a
  d vvv<a1 -1 (dom(a)Idom(b))={}
  d vvv<a1 -1 isfunc(b)
  d vvv<a1 -1 isfunc(a)
  d vvvcccc:mp,mp -13 -6 -1
  d vu<a4 -1 # #
  d u<a4 -1 #r #r
  d vv<a4 -1 $b
  d v<a4 -1 $a
  d <a4 -1 $r
  m sapplyU2
  ```
  </details>

---

> 第 2/6 篇。正文中的 `$` 已转义为 `\$`, 不会触发公式渲染; 代码块内为原文。
> 命令可直接粘贴进游戏命令框；编号是相对编号，从空定理表开始逐行执行即可复现。


- [第一章 命题逻辑](https://hedgedoc.envs.net/IU_LnfotQT2iZjdZId9YFw)
- [第二章 一阶逻辑](https://hedgedoc.envs.net/L8W6ggVbSAOvS451Gs6PHw)
- [第三章 皮亚诺算术](https://hedgedoc.envs.net/oFtjqCXESCirxALGiuvRbw)
- [第四章 ZFC](https://hedgedoc.envs.net/ljOPRep8Qi6hXUek3BvMSg)
- [第五章 数系](https://hedgedoc.envs.net/zvcyamTRRwaRHnGHfEh2kQ)
- [第六章 类型论Σ依赖和前后](https://hedgedoc.envs.net/VlrYi5xMRxqt1FsZgqX_5A)
- [第七章 类型论W良基树前后](https://hedgedoc.envs.net/swx1zhnqS1ShQBuEbePFNQ)
- [第八章 同伦类型论(第1部分)](https://hedgedoc.envs.net/sCGKhuBrSzyRVRMCHG_X1g)
- [第八章 同伦类型论(第2部分)](https://hedgedoc.envs.net/H0kQsIfGQYSLwB-WUnLYxQ)
- [附录](https://hedgedoc.envs.net/h0sDOLJdRUy0TUkqEKNT3g)

# Deductrium 攻略 · 良序定理（第 3/6 篇）

> 承接第 2 篇；本篇：100. senumE_lim ～ 119. sEquiv。
> 第 1 篇有前言、符号定义与完整定理栈。

## 证明（续）

<a id="senumE_lim"></a>
- 100. senumE_lim:(∃f:enum(f,λ,A))
  条件: ord(λ) , (Vμ:((μ∈λ)→(∃f:enum(f,μ,A)))) , lim_ord(λ)
  <details>
  <summary><b>证明过程</b></summary>

  ```
  hyp ord(λ)
  hyp (Vμ:((μ@λ)>(Ef:enum(f,μ,A))))
  hyp lim_ord(λ)
  d vc:dE!,<.<>2 μ μ@λ f g enum(f,μ,A)
  d u<sord@ord 0 μ μ
  d vvv>>>senum= x f₁ f₂
  d v:.Vnf>:v:.Vnf>,<<.<>1,<<.<>1 -1
  d vcvu<a4 -1 g g
  d vcu<a4 -1 f f
  d u<a4 -1 μ μ
  d v.t -6 -1
  d vcvv.&m2 -1
  d vc:#:.&,mp -9 1 -1
  d <sarepl@ -1 F
  d <a6 0 F
  d <a6 1 F
  d <a6 2 F
  d vvv::dvenum,.Ve,v.Ve F c f
  d vvvu<a4 -1 μ μ
  d vvv<a1 -1 (f@F)&(c@f)
  d v<a1 -1 (Vf:((f@F)<>(Eμ:((μ@λ)&enum(f,μ,A)))))
  d v.i F (Vf:((f@F)<>(Eμ:((μ@λ)&enum(f,μ,A)))))
  d vc<a6 -1 c
  d vcv<a6 -1 f
  d vcvv<a1 -1 (f@F)&(c@f)
  d vvv.i F c f (f@F)&(c@f)
  d v<a1 -1 (Vf:((f@F)<>(Eμ:((μ@λ)&enum(f,μ,A)))))
  d vcvvc:.Ve:.&1,<<.<>1 -3 -1
  d vcvvc::v<.<>1:e.&2,.Emp,e.&1 -8 -1
  d vcvvc:#:.&2,<:e::sisrel:::sisfunc:::sfuncon,<<.<>1,.&1,<<.<>1,.&1,<<.<>1,.Ve,.Ee -1 -3
  d vcv<a1 -1 c@Union(F)
  d vv.i F c c@Union(F)
  d vvc:dUnion,<<.<>1 -1 f
  d v<a1 -1 (Vf:((f@F)<>(Eμ:((μ@λ)&enum(f,μ,A)))))
  d vcvc:.Emp,.Ee -4 -1
  d vc:sisrel,<<.<>2 -1
  d vvvvvv:dvenum,.Ve F a b₁ b₂ f₁ f₂
  d vvvvvv:v<a4,u<a4 -1 μ f₁ μ
  d vvvvv<a1 -1 (f₁@F)&((a,b₁)@f₁)
  d v<a1 -1 (Vf:((f@F)<>(Eμ:((μ@λ)&enum(f,μ,A)))))
  d vc::<a6,<a6,<a6 -19 a b₁ b₂
  d vcvvv<a6 -1 f₁
  d vcvvvv<a6 -1 f₂
  d vcvvvvv<a4 -1 f₁
  d vcvvvv<a1 -1 (f₁@F)&((a,b₁)@f₁)
  d vvvvv.i F a b₁ b₂ f₁ (f₁@F)&((a,b₁)@f₁)
  d vvvvvc<a6 -1 f₂
  d vvvvvcv.&1 -1
  d v<a1 -1 (Vf:((f@F)<>(Eμ:((μ@λ)&enum(f,μ,A)))))
  d vcvvvvcv:<<.<>1,e.&2 -5 -1
  d vcvvvvcv::::v<.<>1,.Emp,e.&1,e::sfuncon,<<.<>1,.&1,.Ee -11 -1
  d v<a1 -5 (Vf:((f@F)<>(Eμ:((μ@λ)&enum(f,μ,A)))))
  d vcvvvvcv:#:.&2,<<sapply_pair@ -2 -1
  d vcvvvvcv<a1 -1 (f₂@F)&((a,b₂)@f₂)
  d vvvvvvvv:dvenum,.Ve F a b₁ b₂ f₁ f₂ μ₁ μ₂
  d vvvvv<a1 -1 (f₁@F)&((a,b₁)@f₁)
  d vvvvvcv<a1 -1 (f₂@F)&((a,b₂)@f₂)
  d vvvvvcvcvv:v<a4,<a4 -1 f₂ μ₂
  d vvvvvcvcvv<a1 -1 (μ₂@λ)&enum(f₂,μ₂,A)
  d vvvvvvvv.i F a b₁ b₂ f₁ f₂ μ₁ μ₂ (μ₂@λ)&enum(f₂,μ₂,A)
  d vvvvv<a1 -1 (f₁@F)&((a,b₁)@f₁)
  d vvvvvcv<a1 -1 (f₂@F)&((a,b₂)@f₂)
  d vvvvvcvcvvc::#:.&2,<<.<>1,.&1 -4 -1
  d vvvvvcvcv<a1 -1 (μ₁@λ)&enum(f₁,μ₁,A)
  d vvvvvcvcvv:v<a4,<a4 -8 f₁ μ₁
  d vvvvvcvcv<a1 -1 (μ₁@λ)&enum(f₁,μ₁,A)
  d vvvvvvv.i F a b₁ b₂ f₁ f₂ μ₁ (μ₁@λ)&enum(f₁,μ₁,A)
  d vvvvv<a1 -1 (f₁@F)&((a,b₁)@f₁)
  d vvvvvcv<a1 -1 (f₂@F)&((a,b₂)@f₂)
  d vvvvvcvcvc<a6 -1 μ₂
  d vvvvvcvcvcv::#:.&2,<<.<>1,.&1 -5 -1
  d vvvvvvvvv:dI,<.<>1 F a b₁ b₂ f₁ f₂ μ₁ μ₂ λ λ dom(f₁) dom(f₂)
  d vvvvv<a1 -1 (f₁@F)&((a,b₁)@f₁)
  d vvvvvcv<a1 -1 (f₂@F)&((a,b₂)@f₂)
  d vvvvvcvcv<a1 -1 (μ₁@λ)&enum(f₁,μ₁,A)
  d vvvvvcvcvcv:::sfuncon,<<.<>1,.&2,<<a8 -5 -1 -1
  d vvvvvcvcvcv<a1 -1 (μ₂@λ)&enum(f₂,μ₂,A)
  d vvvvvcvcvcvc:::sfuncon,<<.<>1,.&2,<<a8 -14 -1 -1
  d v::<a6,<a6,<a6 -64 a b₁ b₂
  d vvvv<a6 -1 f₁
  d vvvvv<a6 -1 f₂
  d vvvvvv<a1 -1 (f₂@F)&((a,b₂)@f₂)
  d vvvvv<a1 -1 (f₁@F)&((a,b₁)@f₁)
  d vvvvvcvc<a6 -1 μ₁
  d vvvvvcvcv<a6 -1 μ₂
  d vvvvvcvcvv<a1 -1 (μ₂@λ)&enum(f₂,μ₂,A)
  d vvvvvcvcvvc:#:.&1,<<sord@ord -1 -25
  d vvvvvcvcv<a1 -1 (μ₁@λ)&enum(f₁,μ₁,A)
  d vvvvvcvcv<a1 -27 (μ₁@λ)&enum(f₁,μ₁,A)
  d vvvvvcvcvcv<a1 -20 (μ₂@λ)&enum(f₂,μ₂,A)
  d vvvvvvvvvvvv>senum_apply= F a b₁ b₂ f₁ f₂ μ₁ μ₂ f g x y
  d vvvvv<a1 -1 (f₁@F)&((a,b₁)@f₁)
  d vvvvvcv<a1 -1 (f₂@F)&((a,b₂)@f₂)
  d vvvvvcvcvv:v:v:v<a4,<a4,<a4,<a4 -1 μ₁ μ₂ f₁ f₂
  d vvvvvcvcvv<a1 -1 (μ₂@λ)&enum(f₂,μ₂,A)
  d vvvvvcvcv<a1 -1 (μ₁@λ)&enum(f₁,μ₁,A)
  d vvvvvcvcvcvc:::>.&::.&2,<a1,c.&::.&2,<a1,c.&,.t -9 -8 -7 -1
  d vvvvvcvcvcvccv::>.&1,.t,c.=s -1 λ@S(μ₂)
  d vvvvvcvcvcv:.&2,<:a8,.cs -29 μ₁ μ₂ 0
  d vvvvvcvcvcv<a1 -1 (μ₂@λ)&enum(f₂,μ₂,A)
  d vvvvvvvv:v>>>senum=,<a4 F a b₁ b₂ f₁ f₂ μ₁ μ₂ x μ₂
  d vvvvv<a1 -1 (f₁@F)&((a,b₁)@f₁)
  d vvvvvcv<a1 -1 (f₂@F)&((a,b₂)@f₂)
  d vvvvvcvcvv<a1 -1 (μ₂@λ)&enum(f₂,μ₂,A)
  d vvvvvcvcv<a1 -1 (μ₁@λ)&enum(f₁,μ₁,A)
  d vvvvvcvcvcvc:#:#:#:.&2,<::#:mp,.t,.cs -6 -1 -18 -17
  d vvvvvcvcvcvc:#::vca7,<:a8,.cs,.t -1 λ (λ@S(μ₁))&(λ@S(μ₂)) apply(f₁,λ) -1
  d vvvvvcvcv<a1 -23 (μ₁@λ)&enum(f₁,μ₁,A)
  d vvvvvcvcvcv:#:.&1,<<sord@ord -1 -39
  d vvvvvcvcvcv<a1 -1 (μ₂@λ)&enum(f₂,μ₂,A)
  d vvvvvcvcvv:v:v:v<a4,<a4,<a4,<a4 -18 μ₂ μ₁ f₂ f₁
  d vvvvvcvcvv<a1 -1 (μ₂@λ)&enum(f₂,μ₂,A)
  d vvvvvcvcv<a1 -1 (μ₁@λ)&enum(f₁,μ₁,A)
  d vvvvvcvcvcvc:::>.&::.&2,<a1,c.&::.&2,<a1,c.&,.t -4 -24 -25 -1
  d vvvvvcvcvcvccv:>.&2,.t -1 λ@S(μ₁)
  d vvvvvcvcvcvc<<sordtri -6 -28
  d vvvvvcvcvcvc<:.|m,.|m -19 -10 -2 -1
  d vvvvvcvcvcvcv.t -40 -1
  d v<a1 -1 (Vf:((f@F)<>(Eμ:((μ@λ)&enum(f,μ,A)))))
  d vcvvvvv<a1 -77 (f₂@F)&((a,b₂)@f₂)
  d vcvvvv<a1 -1 (f₁@F)&((a,b₁)@f₁)
  d vcvvvvcvc<a4 -1 f₁
  d vvvvvcv<a1 -75 (f₂@F)&((a,b₂)@f₂)
  d v<a1 -1 (Vf:((f@F)<>(Eμ:((μ@λ)&enum(f,μ,A)))))
  d vcvvvvcvc:<<.<>1,.Ecn -3 -1 μ₁
  d vcvvvvcvc<a4 -5 f₂
  d vvvvvv.i F a b₁ b₂ f₁ f₂ (f₂@F)&((a,b₂)@f₂)
  d vvvvvvc.&1 -1
  d vvvvv<a1 -1 (f₁@F)&((a,b₁)@f₁)
  d v<a1 -1 (Vf:((f@F)<>(Eμ:((μ@λ)&enum(f,μ,A)))))
  d vcvvvvcvc:<<.<>1,.Ecn -5 -1 μ₂
  d vcvvvvcvc::.Emp,.Ee,:.Emp,.Ee -13 -7 -1
  d vcvvvvcvc<a4 -1 a
  d vvvvvv:v:::a7:storel,.=r@:d{@|},.<>t,<.<>2,<a4 F a b₁ b₂ f₁ f₂ P P (a,b₁) f₁
  d vvvvv<a1 -1 (f₁@F)&((a,b₁)@f₁)
  d vvvvvcv:#::.&2:sispair_pair,.&,mp -1 -89
  d vvvvvcv::sPr1:a7,.=r@:<storel_Pr1,<<.<>2 -1
  d vvvvvcv<a1 -1 (f₂@F)&((a,b₂)@f₂)
  d v<a1 -1 (Vf:((f@F)<>(Eμ:((μ@λ)&enum(f,μ,A)))))
  d vvvvvv:v:::a7:storel,.=r@:d{@|},.<>t,<.<>2,<a4 F a b₁ b₂ f₁ f₂ P P (a,b₂) f₂
  d vvvvvv<a1 -1 (f₂@F)&((a,b₂)@f₂)
  d vvvvvvc:#::.&2:sispair_pair,.&,mp -1 -15
  d vvvvvvc::sPr1:a7,.=r@:<storel_Pr1,<<.<>2 -1
  d vvvvv<a1 -1 (f₁@F)&((a,b₁)@f₁)
  d v<a1 -1 (Vf:((f@F)<>(Eμ:((μ@λ)&enum(f,μ,A)))))
  d vcvvvvcvc:#::dI:.&,<<.<>2,mp -13 -7 -1
  d vvvvvv:v<a4,u<a4 -110 μ f₂ μ
  d vvvvvv<a1 -1 (f₂@F)&((a,b₂)@f₂)
  d v<a1 -1 (Vf:((f@F)<>(Eμ:((μ@λ)&enum(f,μ,A)))))
  d vcvvvvv<a4 -107 f₂
  d vcvvvvv<a1 -1 (f₂@F)&((a,b₂)@f₂)
  d v<a1 -24 (Vf:((f@F)<>(Eμ:((μ@λ)&enum(f,μ,A)))))
  d vcvvvvvc:<<.<>1,e.&2 -2 -1
  d vcvvvvvc::::v<.<>1,.Emp,e.&1,e::sfuncon,<<.<>1,.&1,.Ee -5 -1
  d v<a1 -28 (Vf:((f@F)<>(Eμ:((μ@λ)&enum(f,μ,A)))))
  d vcvvvvvc:#:.&2,<<sapply_pair@ -2 -1
  d vcvvvv<a1 -1 (f₁@F)&((a,b₁)@f₁)
  d vcvvvvcvc::.=s,.=t,.=t -104 -12 -1
  d vcvvv<a1 -1 (a,b₂)@Union(F)
  d vcvvv<a1 -1 (a,b₁)@Union(F)
  d vvvv.i F a b₁ b₂ (a,b₁)@Union(F)
  d vvvvc:dUnion,<<.<>1 -1 f₁
  d vvvvc<a1 -1 (a,b₂)@Union(F)
  d v<a1 -1 (Vf:((f@F)<>(Eμ:((μ@λ)&enum(f,μ,A)))))
  d vvvv.i F a b₁ b₂ (a,b₂)@Union(F)
  d vvvvc:dUnion,<<.<>1 -1 f₂
  d vvvv<a1 -1 (a,b₁)@Union(F)
  d v<a1 -1 (Vf:((f@F)<>(Eμ:((μ@λ)&enum(f,μ,A)))))
  d vcvvvcc::.Emp,.Ee,:.Emp,.Ee -9 -5 -1
  d vc:soneval,<<.<>2 -1
  d vvv.i F P f (f@F)&(dom(f)=P)
  d vvv::dvenum,.Ve,v.Ve F P f
  d vvvu<a4 -1 μ μ
  d vvvv:<.<>1,c.&1 -1
  d vvvvc::sfuncon,<<.<>1,.&2 -1
  d vvv<a1 -1 (f@F)&(dom(f)=P)
  d vvvc:.&2,<<a8 -6 -1 0
  d vvvcv:>.&2,.t -1 μ@λ
  d vvvcv:>.&1:c.=s,c.& -1
  d v<a1 -1 (Vf:((f@F)<>(Eμ:((μ@λ)&enum(f,μ,A)))))
  d vc<a6 -159 P
  d vcv<a6 -1 f
  d vcvv<a1 -1 (f@F)&(dom(f)=P)
  d v<a1 -13 (Vf:((f@F)<>(Eμ:((μ@λ)&enum(f,μ,A)))))
  d vcvvc:.Ve:.&1,<<.<>1 -2 -1
  d vcvvc:d{|@}:.Emp,<<.<>2 -6 -1
  d vcv<a1 -1 P@{dom(f)|f@F}
  d vv.i F P P@{dom(f)|f@F}
  d vvc:d{|@},<<.<>1 -1
  d v<a1 -1 (Vf:((f@F)<>(Eμ:((μ@λ)&enum(f,μ,A)))))
  d vcvc:.Emp,.Ee -4 -1
  d vcv<a6 -11 μ
  d vcvv<a6 -1 f
  d vcvvv<a1 -1 enum(f,μ,A)
  d vcvv<a1 -1 (μ@λ)&(S(μ)=P)
  d vvv.i F P μ (μ@λ)&(S(μ)=P)
  d vvvc<a6 -1 f
  d vvvcv<a1 -1 enum(f,μ,A)
  d vvvv.i F P μ f enum(f,μ,A)
  d vvv<a1 -1 (μ@λ)&(S(μ)=P)
  d vvvcvc::.&1,.&,.Ei -3 -1 μ
  d v<a1 -1 (Vf:((f@F)<>(Eμ:((μ@λ)&enum(f,μ,A)))))
  d vcvvcvc:.Ve,<<.<>2 -8 -1
  d vvvv::dvenum,.Ve,v.Ve F P μ f
  d vvvv<a4 -1 μ
  d vvvv<a1 -1 enum(f,μ,A)
  d vvvvc:<<.<>1,.&1 -1 -8
  d vvv<a1 -1 (μ@λ)&(S(μ)=P)
  d vvvcvc:::sfuncon,<<.<>1,.&2:.&2,.=t -1 -11
  d v<a1 -1 (Vf:((f@F)<>(Eμ:((μ@λ)&enum(f,μ,A)))))
  d vcvvcvc:.&,.Ei -8 -1 f
  d vcvvcvc:d{|@},<<.<>2 -1
  d v<a6 -197 P
  d vv<a6 -1 μ
  d vvv<a1 -1 (μ@λ)&(S(μ)=P)
  d vvvc:.Ve:.&1,mp -1 -20
  d v<a1 -1 (Vf:((f@F)<>(Eμ:((μ@λ)&enum(f,μ,A)))))
  d vcvvc:.Emp,.Ee -6 -1
  d vcv<a1 -1 P@{S(μ)|μ@λ}
  d vv.i F P P@{S(μ)|μ@λ}
  d vvc:d{|@},<<.<>1 -1
  d v<a1 -1 (Vf:((f@F)<>(Eμ:((μ@λ)&enum(f,μ,A)))))
  d vcvc:.Emp,.Ee -4 -1
  d vc:v.<>,<sext -33 -1
  d vsdomUnion{|@} F F f
  d v<a1 -1 (Vf:((f@F)<>(Eμ:((μ@λ)&enum(f,μ,A)))))
  d vc<<a8 -3 -1 0
  d v<slim_UnionS -211 μ
  d v<a1 -1 (Vf:((f@F)<>(Eμ:((μ@λ)&enum(f,μ,A)))))
  d vc:#:.=s,.=t -3 -1
  d vc:sfuncon:::sisfunc:.&,<<.<>2,.&,<<.<>2 -195 -61 -1
  d vc:#:sn@self,<<a8 -2 dom(Union(F)) 1
  d vc<<sfunconS -2 -1 A
  d vv::::a7:dS,.=r@:dU,.<>t::.<>i:d{.},.<>r|,.<>t,<.<>1 F z z λ
  d v<a1 -1 (Vf:((f@F)<>(Eμ:((μ@λ)&enum(f,μ,A)))))
  d vvvvv::dvenum,.Ve,v.Ve F z x μ f
  d vvvvv<a4 -1 μ
  d vvvvv<a1 -1 enum(f,μ,A)
  d vvvvv.i F z x μ f enum(f,μ,A)
  d vvvvvc<<.<>1 -2 -1
  d vvvvvc:sfuncon:.&1,<<.<>1 -1
  d vvvvvc:.&2:sdom_restr,<<a8 -1 f z 0
  d vvvv<a1 -1 (μ@λ)&(S(μ)=x)
  d vvv<a1 -1 (x@{S(μ)|μ@λ})&(z@x)
  d v<a6 -230 z
  d vv<a6 -1 x
  d vvv<a6 -1 μ
  d vvvv<a6 -1 f
  d vvvv<a1 -1 (μ@λ)&(S(μ)=x)
  d v<a6 -233 z
  d vv<a6 -1 x
  d vvv<a6 -1 μ
  d vvvv<a6 -1 f
  d vvvv<a1 -1 (μ@λ)&(S(μ)=x)
  d vvvv.i F z x μ (μ@λ)&(S(μ)=x)
  d vvvvc<a6 -1 f
  d vvvvcv:#:.&1,<<slimS@ -3 -1
  d vvvvcv<<sord@ord -9 -1
  d vvvvcv<a1 -1 enum(f,μ,A)
  d vvv<a1 -1 (x@{S(μ)|μ@λ})&(z@x)
  d vvv<a1 -5 (x@{S(μ)|μ@λ})&(z@x)
  d vvv.i F z x (x@{S(μ)|μ@λ})&(z@x)
  d vvvc<a6 -1 μ
  d vvvcv<a6 -1 f
  d vvvcv<a1 -1 (μ@λ)&(S(μ)=x)
  d vvvcvcv::a7:.&2,.=r@:.&2,<<.<>2 -5 -1
  d vvvcvcv<a1 -1 enum(f,μ,A)
  d vvvcvcvc:#::sIs:<<sord@I,.=t,.=t -24 -8 -1
  d vvvvvc::sisfunc:.&1,<<.<>1,<:>>:sisfunc::<sisrel_restr:<soneval_restr,.&,<<.<>2,.&m2 -28 z
  d vvvv<a1 -1 (μ@λ)&(S(μ)=x)
  d vvv<a1 -1 (x@{S(μ)|μ@λ})&(z@x)
  d vvvcvcvc:#::simage:<srange{|@},.=t,<<a8 -4 -1 φ 0
  d vv<a1 -1 z@λ
  d v<a1 -1 (Vf:((f@F)<>(Eμ:((μ@λ)&enum(f,μ,A)))))
  d vvvv<a1 -34 (μ@λ)&(S(μ)=x)
  d vvv<a1 -1 (x@{S(μ)|μ@λ})&(z@x)
  d vvv<a1 -19 (x@{S(μ)|μ@λ})&(z@x)
  d vvvcvcv:d<:<::strans:::sord,<<.<>1,.&1,<<.<>1,<a4,<<.<>1 -1 -12 #1 φ #2 #3
  d vvvcvcv<a1 -1 enum(f,μ,A)
  d vvvcvcvc::.&2,.=s,<<a8 -4 -1 0
  d vvvcvcvcv:#:.i,c:::a7:sdom_restr,.=r@:dI,.<>t:.&,<<.<>2 -1
  d vvvcvcvc:#::.&1,<a6,v:#:<sapply_restr,.t -1 -6
  d vv<a1 -1 z@λ
  d v<a1 -1 (Vf:((f@F)<>(Eμ:((μ@λ)&enum(f,μ,A)))))
  d vc<a6 -54 z
  d vcv<a6 -1 x
  d vcvv<a6 -1 μ
  d vcvvv<a6 -1 f
  d vcvvvv:sfuncon,<<.<>1 -1
  d vcv<a1 -1 z@λ
  d vv<a1 -43 z@λ
  d vv.i F z z@λ
  d vvc<a6 -1 x
  d vvcv<a6 -1 μ
  d vvcvv<a6 -1 f
  d vvcvvv:d<:<::strans:::sord,<<.<>1,.&1,<<.<>1,<a4,<<.<>1 -5 -1 #1 φ #2 #3
  d v<a1 -1 (Vf:((f@F)<>(Eμ:((μ@λ)&enum(f,μ,A)))))
  d vcvcvvv::.&2,.=s,<<a8 -8 -1 0
  d v.areg F
  d v<a4 -1 {λ}
  d v:#:::d{.}:a7,<<.<>2,s=n{},mp -1
  d ve::d{.}:.<>i,.<>r&,<<.<>1 -1
  d ve<:a8,.&m2 -1 0
  d v.Ee -1
  d v<a1 -1 (Vf:((f@F)<>(Eμ:((μ@λ)&enum(f,μ,A)))))
  d vc:.=s:::sdom_pair,.=s,<<a8,<<a8 -76 -1 λ A 0 1
  d vc<a6 -1 z
  d vcv<a6 -1 x
  d vcvv<a6 -1 μ
  d vcvvv<a6 -1 f
  d vcvvvv<a6 -1 φ
  d vcv<a1 -1 z@λ
  d vcvcvvv:#:<a6,v:#::.&1:sisfunc_pair,<<<sapplyU1,.t -15 -23 -1
  d vcvcvvv<a1 -1 enum(f,μ,A)
  d vcvcvv<a1 -1 (μ@λ)&(S(μ)=x)
  d vcvcv<a1 -1 (x@{S(μ)|μ@λ})&(z@x)
  d vvvcvcvcvc<sapply -37
  d v<a1 -1 (Vf:((f@F)<>(Eμ:((μ@λ)&enum(f,μ,A)))))
  d vc<a6 -297 z
  d vcv<a6 -1 x
  d vcvv<a6 -1 μ
  d vcvvv<a6 -1 f
  d vcvvvv<a1 -1 enum(f,μ,A)
  d vcvvv<a1 -1 (μ@λ)&(S(μ)=x)
  d vvvvcv<a1 -69 enum(f,μ,A)
  d vvvv<a1 -87 (μ@λ)&(S(μ)=x)
  d vvvvcvc::.&1,.&,.Ei -2 -1 μ
  d v<a1 -1 (Vf:((f@F)<>(Eμ:((μ@λ)&enum(f,μ,A)))))
  d vcvvvcvc:.Ve,<<.<>2 -5 -1
  d vcvvvcvc:d<:<s<Union,<<.<>1 -1 φ
  d vcvvvcvcu<a4 -1 φ (φ,apply(f,φ))
  d vcvv<a1 -1 (x@{S(μ)|μ@λ})&(z@x)
  d vcvvcvcvcv.t -15 -1
  d vcvvvv<a1 -45 enum(f,μ,A)
  d vcvvv<a1 -1 (μ@λ)&(S(μ)=x)
  d vcvv<a1 -1 (x@{S(μ)|μ@λ})&(z@x)
  d vcvvcvcvc:#:<a6,v:#::.&1,<sapply_pair@,.t -4 -1
  d vcv<a1 -1 z@λ
  d vcvcvcvcvcvc.=t -23 -1
  d vc<a6 -107 z
  d vcv<a6 -1 x
  d vcvv<a6 -1 μ
  d vcvvv<a6 -1 f
  d vcvvvv:sfuncon,<<.<>1 -1
  d vcv<a1 -1 z@λ
  d vvcvvv<::d<:s<S,<<.<>1,<a4 -51 #
  d vvcvvv:d<:<::strans:::sord:<sordS,<<.<>1,.&1,<<.<>1,<a4,<<.<>1 -56 -1 #1 φ #2 #3
  d v<a1 -1 (Vf:((f@F)<>(Eμ:((μ@λ)&enum(f,μ,A)))))
  d vcvcvvv::.&2,.=s,<<a8 -4 -1 0
  d vcvcvvvv:#:.i,c:::a7:sdom_restr,.=r@:dI,.<>t:.&,<<.<>2 -1
  d vcvcvvv:#::.&1,<a6,v:#:<sapply_restr,.t -1 -6
  d vcvcvvv<a1 -1 enum(f,μ,A)
  d vcvcvv<a1 -1 (μ@λ)&(S(μ)=x)
  d vcvcv<a1 -1 (x@{S(μ)|μ@λ})&(z@x)
  d vcvcvcvcvcvc::#:.=s,.=t:.=s,.=t -71 -16 -1
  d vcvcvcvcvcs{|@}= -1
  d vcvvvv:.&2:sdom_restr,<<a8 -13 Union(F)U{(λ,A)} z 0
  d vcv<a1 -1 z@λ
  d v<a1 -68 (Vf:((f@F)<>(Eμ:((μ@λ)&enum(f,μ,A)))))
  d v<a1 -14 (Vf:((f@F)<>(Eμ:((μ@λ)&enum(f,μ,A)))))
  d vcvcvvv:#::sIs::<sordS,<<sord@I,.=t,.=t -3 -2 -1
  d vcvvvv::sisfunc:.&1,<<.<>1,<:>>:sisfunc::<sisrel_restr:<soneval_restr,.&,<<.<>2,.&m2 -18 z
  d vcv<a1 -1 z@λ
  d vcvcvvv:#::simage:<srange{|@},.=t,<<a8 -3 -1 φ 0
  d vcvcvvv<a1 -1 enum(f,μ,A)
  d vcvcvv<a1 -1 (μ@λ)&(S(μ)=x)
  d vcvcv<a1 -1 (x@{S(μ)|μ@λ})&(z@x)
  d vcvcvcvcvc:.=t:.=s,.=t -94 -12 -1
  d vcv<a1 -59 z@λ
  d v<a1 -75 (Vf:((f@F)<>(Eμ:((μ@λ)&enum(f,μ,A)))))
  d vcvcvvv::a7:.&2,.=r@,<<.<>2 -81 -1
  d vcvcvvv:.&1:sisfunc_pair,<<<<sapplyU1 -82 -3 -1
  d vcvcvvv<a1 -1 enum(f,μ,A)
  d vcvcvv<a1 -1 (μ@λ)&(S(μ)=x)
  d vcvcv<a1 -1 (x@{S(μ)|μ@λ})&(z@x)
  d vcvv<a1 -47 (x@{S(μ)|μ@λ})&(z@x)
  d vvvcvcvc::a7:.&2,.=r@,<<.<>2 -101 -110
  d vvvcvcvc<sapply -1
  d v<a1 -1 (Vf:((f@F)<>(Eμ:((μ@λ)&enum(f,μ,A)))))
  d vcvvcvcvc<::d<:<s<Union,<<.<>1,<a4 -4 -1 #1
  d vcvvcvcvc:.&1,<<sapply_pair@ -45 -1
  d vcv<a1 -1 z@λ
  d vcvcvcvcvc.=t -8 -1
  d vvvv<a1 -144 (μ@λ)&(S(μ)=x)
  d vvv<a1 -1 (x@{S(μ)|μ@λ})&(z@x)
  d vvvcvcvc::.&2,.Ve,mp -1 -119
  d vv<a1 -1 z@λ
  d v<a1 -1 (Vf:((f@F)<>(Eμ:((μ@λ)&enum(f,μ,A)))))
  d vcvcvcvcvc:.=s,<<a8 -6 -1 0
  d vcvcvcvcvc<<a8 -22 -1 0
  d v<a6 -375 z
  d vv<a6 -1 x
  d vvv<a6 -1 μ
  d vvvv<a1 -1 (μ@λ)&(S(μ)=x)
  d vvvvc:.Ve:.&1,mp -1 -140
  d vvv<a1 -1 (x@{S(μ)|μ@λ})&(z@x)
  d vv<a1 -1 z@λ
  d v<a1 -1 (Vf:((f@F)<>(Eμ:((μ@λ)&enum(f,μ,A)))))
  d vcvcvcvc:.Emp,.Ee -9 -1
  d vvvc:d{|@}:.&1,<<.<>1 -138
  d vv<a1 -1 z@λ
  d v<a1 -1 (Vf:((f@F)<>(Eμ:((μ@λ)&enum(f,μ,A)))))
  d vcvcvc:.Emp,.Ee -4 -1
  d vv<a1 -154 z@λ
  d vvc::a7:<slim_UnionS,.=r@,<<.<>1 -1 -113 μ
  d vvc:dUnion,<<.<>1 -1 x
  d v<a1 -1 (Vf:((f@F)<>(Eμ:((μ@λ)&enum(f,μ,A)))))
  d vcvc:.Emp,.Ee -5 -1
  d vc:sfuncon,<<.<>1 -178
  d v::a7:sdom_pair,.=r@::d{.}:a7,<<.<>2,<<.<>2 F λ A
  d v<a1 -1 (Vf:((f@F)<>(Eμ:((μ@λ)&enum(f,μ,A)))))
  d vc:.&1:sisfunc_pair,<<<<sapplyU2 -3 -106 -1
  d vc:#:sapply_pair,.=t -1
  d vc:.&2:sdom_restr,<<a8 -5 Union(F) λ 0
  d vc:#:sIi,.=t -1
  d vc::sisfunc:.&1,<<.<>1,<:>>:sisfunc::<sisrel_restr:<soneval_restr,.&,<<.<>2,.&m2 -7 λ
  d vc:#::simage:<srange{|@},.=t,<<a8 -2 -1 μ 0
  d vc:sfuncon,<<.<>1 -185
  d v:d<:s<S,<<.<>1 F μ λ
  d v<a1 -1 (Vf:((f@F)<>(Eμ:((μ@λ)&enum(f,μ,A)))))
  d vc::.&2,.=s,<<a8 -3 -1 0
  d vcv:#:.i,c:::a7:sdom_restr,.=r@:dI,.<>t:.&,<<.<>2 -1
  d vc:#:<a6,v:#::.&1,<sapply_restr,.t -1 -5
  d vcu::a7:.&2,.=r@,<.<>2 -15 μ μ
  d vc<a6 -119 μ
  d vc:#:<a6,v:#::.&1:sisfunc_pair,<<<sapplyU1,.t -2 -17 -1
  d vcv:#:.i,c:::a7:sdom_restr,.=r@:dI,.<>t:.&,<<.<>2 -3
  d vc:#:<a6,v:#::.&1,<sapply_restr,.t -1 -19
  d vcvc:.=t:.=s,.=t -6 -3 -1
  d vcs{|@}= -1
  d vc:.&2:sdom_restr,<<a8 -13 Union(F)U{(λ,A)} λ 0
  d vc:#::sIs:sIS,.=t,.=t -1
  d vc::sisfunc:.&1,<<.<>1,<:>>:sisfunc::<sisrel_restr:<soneval_restr,.&,<<.<>2,.&m2 -15 λ
  d vc:#::simage:<srange{|@},.=t,<<a8 -2 -1 μ 0
  d vc::#:.=s,.=t:.=s,.=t -18 -5 -1
  d vc<a8 -1 (A\image(Union(F),λ))={} 0
  d vcc:<.ni,.>FU -1 apply(Union(F)U{(λ,A)},λ)=choice(A\image(Union(F)U{(λ,A)},λ))
  d vc:<a1,c:<a1,.& -25 -1 (A\image(Union(F)U{(λ,A)},λ))={}
  d vccu<::>.=s:a8,.t,.cs -1 z z λ -1
  d vccv::>.=s:a8,.t,cmp -1 2
  d vccv::>.=s:a8,.t,cmp -1 3
  d vccv::>.=s:a8,.t,cmp -1 -2
  d vccv::>.=s:a8,.t,cmp -1 4
  d vc:<a1,cv.|m -36 -1
  d vc:<a1,cv.t -210 -1
  d vc:<a1,c.& -213 -1
  d v:dvenum,.Ve F
  d v:v<a4,<a4 -1 Union(F)U{(λ,A)} λ
  d v<a1 -1 (Vf:((f@F)<>(Eμ:((μ@λ)&enum(f,μ,A)))))
  d vc:#:<.<>2,.t -4 -1
  d v.Erp F enum(f,λ,A) f Union(F)U{(λ,A)}
  d v<a1 -1 (Vf:((f@F)<>(Eμ:((μ@λ)&enum(f,μ,A)))))
  d vc.t -3 -1
  d vc<<sfunconS -223 -222 choice(A\image(Union(F),λ))
  d vc<a6 -1 z
  d vcv<a6 -1 x
  d vcvv<a6 -1 μ
  d vcvvv<a6 -1 f
  d vcvvvv:sfuncon,<<.<>1 -1
  d vcvvvv:.&2:sdom_restr,<<a8 -1 Union(F)U{(λ,choice(A\image(Union(F),λ)))} z 0
  d vcv<a1 -1 z@λ
  d vv<a6 -212 x
  d vvv<a6 -1 μ
  d vvvv<a6 -1 f
  d vvvvv:::slim_ord,<<.<>1,.&1,.&1 -1
  d vv<a1 -1 z@λ
  d v<a1 -1 (Vf:((f@F)<>(Eμ:((μ@λ)&enum(f,μ,A)))))
  d vv.i F z z@λ
  d vvc<a6 -1 x
  d vvcv<a6 -1 μ
  d vvcvv<a6 -1 f
  d vvcvvv<::d<:s<S,<<.<>1,<a4 -1 #
  d v<a1 -1 (Vf:((f@F)<>(Eμ:((μ@λ)&enum(f,μ,A)))))
  d vcvcvvv:#::sIs::<sordS,<<sord@I,.=t,.=t -13 -7 -1
  d vcvvvv::sisfunc:.&1,<<.<>1,<:>>:sisfunc::<sisrel_restr:<soneval_restr,.&,<<.<>2,.&m2 -16 z
  d vcv<a1 -1 z@λ
  d vcvcvvv:#::simage:<srange{|@},.=t,<<a8 -3 -1 φ 0
  d vcvcvvv<a1 -1 enum(f,μ,A)
  d vcvcvv<a1 -1 (μ@λ)&(S(μ)=x)
  d vcvcv<a1 -1 (x@{S(μ)|μ@λ})&(z@x)
  d vcv<a1 -22 z@λ
  d vvcvvv:d<:<::strans:::sord:<sordS,<<.<>1,.&1,<<.<>1,<a4,<<.<>1 -16 -10 #1 φ #2 #3
  d v<a1 -1 (Vf:((f@F)<>(Eμ:((μ@λ)&enum(f,μ,A)))))
  d vcvcvvv::.&2,.=s,<<a8 -3 -1 0
  d vcvcvvvv:#:.i,c:::a7:sdom_restr,.=r@:dI,.<>t:.&,<<.<>2 -1
  d vcvcvvv:#:<a6,v:#::.&1,<sapply_restr,.t -1 -5
  d vcvcvvv<a1 -1 enum(f,μ,A)
  d vcvcvv<a1 -1 (μ@λ)&(S(μ)=x)
  d vcvcv<a1 -1 (x@{S(μ)|μ@λ})&(z@x)
  d vcv<a6 -205 x
  d vcvv<a6 -1 μ
  d vcvvv<a6 -1 f
  d vcvvvv:sfuncon,<<.<>1 -1
  d vcv<a1 -1 z@λ
  d vvcvvv:d<:<::strans:::sord,<<.<>1,.&1,<<.<>1,<a4,<<.<>1 -29 -24 #1 φ #2 #3
  d v<a1 -1 (Vf:((f@F)<>(Eμ:((μ@λ)&enum(f,μ,A)))))
  d vcvcvvv::.&2,.=s,<<a8 -3 -1 0
  d vc:.=s:::sdom_pair,.=s,<<a8,<<a8 -268 -193 λ choice(A\image(Union(F),λ)) 0 1
  d vc<a6 -1 z
  d vcv<a6 -1 x
  d vcvv<a6 -1 μ
  d vcvvv<a6 -1 f
  d vcvvvv<a6 -1 φ
  d vcv<a1 -1 z@λ
  d vcvcvvv:#:<a6,v:#::.&1:sisfunc_pair,<<<sapplyU1,.t -8 -11 -1
  d vcvcvvv<a1 -1 enum(f,μ,A)
  d vcvcvv<a1 -1 (μ@λ)&(S(μ)=x)
  d vcvcv<a1 -1 (x@{S(μ)|μ@λ})&(z@x)
  d vvvvv::dvenum,.Ve,v.Ve F z x μ f
  d vvvvv<a4 -1 μ
  d vvvvv<a1 -1 enum(f,μ,A)
  d vvvvv.i F z x μ f enum(f,μ,A)
  d vvvvvc<<.<>1 -2 -1
  d vvvvvc:sfuncon:.&1,<<.<>1 -1
  d vvvv<a1 -1 (μ@λ)&(S(μ)=x)
  d vvv<a1 -1 (x@{S(μ)|μ@λ})&(z@x)
  d vvvv<a1 -52 (μ@λ)&(S(μ)=x)
  d vvvv.i F z x μ (μ@λ)&(S(μ)=x)
  d vvvvc<a6 -1 f
  d vvvvcv::#:.&1,<<sord@ord,<sordS -3 -1
  d vvv<a1 -1 (x@{S(μ)|μ@λ})&(z@x)
  d vvv<a1 -3 (x@{S(μ)|μ@λ})&(z@x)
  d vvv.i F z x (x@{S(μ)|μ@λ})&(z@x)
  d vvvc<a6 -1 μ
  d vvvcv<a6 -1 f
  d vvvcv<a1 -1 (μ@λ)&(S(μ)=x)
  d vvvcvcv::a7:.&2,.=r@:.&2,<<.<>2 -5 -1
  d vvvcvcv:d<:<::strans:::sord,<<.<>1,.&1,<<.<>1,<a4,<<.<>1 -7 -1 #1 φ #2 #3
  d vvvcvcv<a1 -1 enum(f,μ,A)
  d vvvcvcvc::.&2,.=s,<<a8 -14 -1 0
  d vvvcvcvcvc<sapply -1
  d v<a1 -1 (Vf:((f@F)<>(Eμ:((μ@λ)&enum(f,μ,A)))))
  d vcv<a6 -214 x
  d vcvv<a6 -1 μ
  d vcvvv<a6 -1 f
  d vcvvvv<a1 -1 enum(f,μ,A)
  d vcvvv<a1 -1 (μ@λ)&(S(μ)=x)
  d vvvvcv<a1 -19 enum(f,μ,A)
  d vvvv<a1 -27 (μ@λ)&(S(μ)=x)
  d vvvvcvc::.&1,.&,.Ei -2 -1 μ
  d v<a1 -1 (Vf:((f@F)<>(Eμ:((μ@λ)&enum(f,μ,A)))))
  d vcvvvcvc:.Ve,<<.<>2 -5 -1
  d vcvvvcvc:d<:<s<Union,<<.<>1 -1 φ
  d vcvvvcvcu<a4 -1 φ (φ,apply(f,φ))
  d vcvv<a1 -1 (x@{S(μ)|μ@λ})&(z@x)
  d vcvvcvcvcv.t -14 -1
  d vcvvvv<a1 -54 enum(f,μ,A)
  d vcvvv<a1 -1 (μ@λ)&(S(μ)=x)
  d vcvv<a1 -1 (x@{S(μ)|μ@λ})&(z@x)
  d vcvvcvcvc:#:<a6,v:#::.&1,<sapply_pair@,.t -4 -1
  d vcv<a1 -1 z@λ
  d vcvcvcvcvcvc.=t -44 -1
  d vvvcvcvcv:#:.i,c:::a7:sdom_restr,.=r@:dI,.<>t:.&,<<.<>2 -23
  d vvvcvcvc:#:<a6,v:#::.&1,<sapply_restr,.t -1 -38
  d vv<a1 -1 z@λ
  d v<a1 -1 (Vf:((f@F)<>(Eμ:((μ@λ)&enum(f,μ,A)))))
  d vcvcvcvcvcvc:.=t:.=s,.=t -68 -5 -1
  d vcvcvcvcvcs{|@}= -1
  d vvvvvc:.&2:sdom_restr,<<a8 -45 f z 0
  d vvvv<a1 -1 (μ@λ)&(S(μ)=x)
  d vvv<a1 -1 (x@{S(μ)|μ@λ})&(z@x)
  d vvvvcv<a1 -42 enum(f,μ,A)
  d vvv<a1 -1 (x@{S(μ)|μ@λ})&(z@x)
  d vvvcvcv<a1 -37 enum(f,μ,A)
  d vvvcvcvc:#::sIs:<<sord@I,.=t,.=t -4 -2 -1
  d vvvvvc::sisfunc:.&1,<<.<>1,<:>>:sisfunc::<sisrel_restr:<soneval_restr,.&,<<.<>2,.&m2 -52 z
  d vvvv<a1 -1 (μ@λ)&(S(μ)=x)
  d vvv<a1 -1 (x@{S(μ)|μ@λ})&(z@x)
  d vvvcvcvc:#::simage:<srange{|@},.=t,<<a8 -4 -1 φ 0
  d vv<a1 -1 z@λ
  d v<a1 -1 (Vf:((f@F)<>(Eμ:((μ@λ)&enum(f,μ,A)))))
  d vcvcvcvcvc:.=t:.=s,.=t -92 -14 -1
  d vcv<a1 -71 z@λ
  d v<a1 -103 (Vf:((f@F)<>(Eμ:((μ@λ)&enum(f,μ,A)))))
  d vcvcvvv::a7:.&2,.=r@,<<.<>2 -81 -1
  d vcvcvvv:.&1:sisfunc_pair,<<<<sapplyU1 -82 -3 -1
  d vcvcvvv<a1 -1 enum(f,μ,A)
  d vcvcvv<a1 -1 (μ@λ)&(S(μ)=x)
  d vcvcv<a1 -1 (x@{S(μ)|μ@λ})&(z@x)
  d vcvv<a1 -38 (x@{S(μ)|μ@λ})&(z@x)
  d vvvcvcvc::a7:.&2,.=r@,<<.<>2 -65 -17
  d vvvcvcvc<sapply -1
  d v<a1 -1 (Vf:((f@F)<>(Eμ:((μ@λ)&enum(f,μ,A)))))
  d vcvvcvcvc<::d<:<s<Union,<<.<>1,<a4 -4 -1 #
  d vcvvcvcvc:.&1,<<sapply_pair@ -36 -1
  d vcv<a1 -1 z@λ
  d vcvcvcvcvc.=t -8 -1
  d vvvv<a1 -75 (μ@λ)&(S(μ)=x)
  d vvv<a1 -1 (x@{S(μ)|μ@λ})&(z@x)
  d vvvcvcvc::.&2,.Ve,mp -1 -26
  d vv<a1 -1 z@λ
  d v<a1 -1 (Vf:((f@F)<>(Eμ:((μ@λ)&enum(f,μ,A)))))
  d vcvcvcvcvc:.=s,<<a8 -6 -1 0
  d vcvcvcvcvc:.=s,<<a8 -22 -1 0
  d vv<a6 -204 x
  d vvv<a6 -1 μ
  d vvvv<a1 -1 (μ@λ)&(S(μ)=x)
  d vvvvc:.Ve:.&1,mp -1 -80
  d vvv<a1 -1 (x@{S(μ)|μ@λ})&(z@x)
  d vv<a1 -1 z@λ
  d v<a1 -1 (Vf:((f@F)<>(Eμ:((μ@λ)&enum(f,μ,A)))))
  d vcvcvcvc:.Emp,.Ee -8 -1
  d vvvc:d{|@}:.&1,<<.<>1 -80
  d vv<a1 -1 z@λ
  d v<a1 -1 (Vf:((f@F)<>(Eμ:((μ@λ)&enum(f,μ,A)))))
  d vcvcvc:.Emp,.Ee -4 -1
  d vv<a1 -357 z@λ
  d vvc::a7:<slim_UnionS,.=r@,<<.<>1 -1 -140 μ
  d vvc:dUnion,<<.<>1 -1 x
  d v<a1 -1 (Vf:((f@F)<>(Eμ:((μ@λ)&enum(f,μ,A)))))
  d vcvc:.Emp,.Ee -5 -1
  d vc:sfuncon,<<.<>1 -158
  d vc::.&2,.=s,<<a8 -1 -193 0
  d vcv:#:.i,c:::a7:sdom_restr,.=r@:dI,.<>t:.&,<<.<>2 -1
  d vc:#:<a6,v:#::.&1,<sapply_restr,.t -1 -3
  d vc<a6 -118 μ
  d vc:#:<a6,v:#::.&1:sisfunc_pair,<<<sapplyU1,.t -193 -208 -1
  d vcvc:.=t:.=s,.=t -3 -1 -190
  d vcs{|@}= -1
  d vc:.&2:sdom_restr,<<a8 -8 Union(F)U{(λ,choice(A\image(Union(F),λ)))} λ 0
  d vc:#::sIs:sIS,.=t,.=t -1
  d vc::sisfunc:.&1,<<.<>1,<:>>:sisfunc::<sisrel_restr:<soneval_restr,.&,<<.<>2,.&m2 -10 λ
  d vc:#::simage:<srange{|@},.=t,<<a8 -2 -1 μ 0
  d vc::#:.=s,.=t:.=s,.=t -207 -5 -1
  d vc<a8 -1 ~((A\image(Union(F),λ))={}) 0
  d vcc.>FU -1 apply(Union(F)U{(λ,choice(A\image(Union(F),λ)))},λ)=A
  d v::a7:sdom_pair,.=r@::d{.}:a7,<<.<>2,<<.<>2 F λ choice(A\image(Union(F),λ))
  d v<a1 -1 (Vf:((f@F)<>(Eμ:((μ@λ)&enum(f,μ,A)))))
  d vc:.&1:sisfunc_pair,<<<<sapplyU2 -220 -131 -1
  d vc:#:sapply_pair,.=t -1
  d vc:#:<a1,c:#:<a1,.& -5 -1 ~((A\image(Union(F)U{(λ,choice(A\image(Union(F),λ)))},λ))={})
  d vc<<a8 -8 -1 -1
  d vccu<::>.=s:a8,.t,.cs -1 z z λ -1
  d vccv::>.=s:a8,.t,cmp -1 3
  d vccv::>.=s:a8,.t,cmp -1 5
  d vccv::>.=s:a8,.t,cmp -1 -3
  d vccv::>.=s:a8,.t,cmp -1 -5
  d vc:<a1,cv.|m -27 -1
  d vc:<a1,cv.t -404 -1
  d vc:<a1,c.& -186 -1
  d v:v<a4,<a4 -194 Union(F)U{(λ,choice(A\image(Union(F),λ)))} λ
  d v<a1 -1 (Vf:((f@F)<>(Eμ:((μ@λ)&enum(f,μ,A)))))
  d vc:#:<.<>2,.t -3 -1
  d v.Erp F enum(f,λ,A) f Union(F)U{(λ,choice(A\image(Union(F),λ)))}
  d v<a1 -1 (Vf:((f@F)<>(Eμ:((μ@λ)&enum(f,μ,A)))))
  d vc.t -3 -1
  d vc:#:#::d|:.i,<<.<>2,<.|m -194 -1
  d :.Emp,.Ee -1 -634
  m senumE_lim
  ```
  </details>

<a id="sord_tri"></a>
- 101. sord_tri:ord(\$α)→(((\$α={})|succ_ord(\$α))|lim_ord(\$α))
  <details>
  <summary><b>证明过程</b></summary>

  ```
  d :c>:.|1,.|1::cc>:.|2,.|1:>>>::slim_ord::.&,.&,<<.<>2,.|2,cc:#:#::d|:.i,<<.<>2,<.|m,c:#:#::d|:.i,<<.<>2,<.|m $α
  m sord_tri
  ```
  </details>

<a id="senumE!"></a>
- 102. senumE!:(Vλ:(ord(λ)→(∃!f:enum(f,λ,A))))
  <details>
  <summary><b>证明过程</b></summary>

  ```
  d sordind (Ef:enum(f,#,A)) #
  d v:dvenum,.Ve λ
  d v:v<a4,<a4 -1 {({},choice(A))} {}
  d vsfuncon_pair λ {} choice(A)
  d v::::dS:sUs,.=t:sU{},.=t,.=s,<<a8 -1 0
  d vv:::a7:::dS:sUs,.=t:sU{},.=t,.=r@:d{.},.<>t,<.<>1 λ z z
  d v:sdom_restr:sI{},.=t λ {({},choice(A))}
  d v::sisrel_pair:soneval{.},.&,<:>>:sisfunc::<sisrel_restr:<soneval_restr,.&,<<.<>2,.&m2 λ {} choice(A) {}
  d v:simage:<srange{|@},.=t -1 x
  d v<<a8 -3 -1 0
  d vvd{|@} λ # # x {} apply(restr({({},choice(A))},{}),x)
  d v:#:v:.nEVn::d{},v.&n1,<<.<>2,v:<.<>1,<<.a30 -1
  d vv::d{},<a4,.<>FF -1 #
  d v<sext -1
  d v:#:.=s,.=t -5 -1
  d vs\{} λ A
  d v:.=s,<<a8 -2 -1 0
  d vsapply_pair λ {} choice(A)
  d v<:a8,.cs -1 A {} -1
  d vc:#::a7,<:schoice,.&1,.=t -1
  d v::>.=s:a8,.t,cmp -1 -1
  d v:.=s,<<a8 -5 -1 1
  d v:.=s,<<a8 -6 -5 -1
  d v:#:<a1,.& -2 -1 ~((A\image({({},choice(A))},{}))={})
  d vu<a1 -1 z z@S({})
  d vvc:.=s,<<a8 -20 -1 -1
  d vvc:.=s,<<a8 -21 -1 -2
  d vvc:.=s,<<a8 -22 -1 -4
  d vvc:.=s,<<a8 -23 -1 2
  d vvc:.=s,<<a8 -24 -1 4
  d v:#:.&,<<.<>2 -28 -26 -1
  d v<.Eirp -1 f {({},choice(A))}
  d v<::>.=s:a8,.t,.cs -1 λ {} 0
  d v<a1 -1 (Vμ:((μ@λ)>(Ef:enum(f,μ,A))))
  d v<a1 -1 ord(λ)
  d v.i λ ord(λ)
  d vc<a1 -1 (Vμ:((μ@λ)>(Ef:enum(f,μ,A))))
  d v.i λ (Vμ:((μ@λ)>(Ef:enum(f,μ,A))))
  d v<a1 -1 ord(λ)
  d vcc>senumE_succ -3 -1
  d vcc>senumE_lim -4 -2
  d vc<sord_tri -6
  d vc<a1 -1 (Vμ:((μ@λ)>(Ef:enum(f,μ,A))))
  d vcc<:.|m,.|m -9 -4 -3 -1
  d mp -44 -1
  d vvv>>>senum= x f₁ f₂
  d v:.Vnf>:v:.Vnf>,<<.<>1,<<.<>1 -1
  d u<a4 -1 λ λ
  d vcu<a4 -1 f f
  d vcvv.&m2 -1
  d vc:dE!,<.<>2 λ ord(λ) f f₂ enum(f,λ,A)
  d vc:#:.&,mp -1 -7 -2
  m senumE!
  ```
  </details>

<a id="senumeration"></a>
- 103. senumeration:ord(\$α)→enum(enumeration(\$A,\$α),\$α,\$A)
  <details>
  <summary><b>证明过程</b></summary>

  ```
  d vsenumE! A
  d :vvc::dE!,<<.<>1,.&1,.Vs -1 #
  d vv:.Enf>,<<.<>2 -1
  d <dfenumeration -1
  d u<a4 -1 # #
  d :v<a4,<a4 -1 $A $α
  m senumeration
  ```
  </details>

<a id="stransUnion"></a>
- 104. stransUnion:(∀\$x:((\$x∈#nf(\$α,\$x))→trans(\$x)))→trans(Union(#nf(\$α,\$x)))
  <details>
  <summary><b>证明过程</b></summary>

  ```
  d v.i α (Vx:((x@α)>trans(x)))
  d vc<a6 -1 y
  d vcv<a6 -1 f
  d vcvv<a4 -1 f
  d vcvv<a1 -1 (f@α)&(y@f)
  d vvv.i α y f (f@α)&(y@f)
  d v<a1 -1 (Vx:((x@α)>trans(x)))
  d vcvvc:#:.&1,mp -3 -1
  d vcvvc:#:.&2,<::strans,<<.<>1,.Ve -1 -2
  d vcvvc:d<,<<.<>1 -1 r
  d vvvc:.&1,u>.& -5 r r@f
  d vvvv.Erp α y f r (p@α)&(r@p) p f
  d vvv<a1 -1 (f@α)&(y@f)
  d vvvcv.t -3 -1
  d vvvcvc:dUnion,<<.<>2 -1
  d v<a1 -1 (Vx:((x@α)>trans(x)))
  d vcvvcv.t -7 -1
  d vcvvc:d<,<<.<>2 -1
  d vcv<a1 -1 y@Union(α)
  d vv.i α y y@Union(α)
  d vvc:dUnion,<<.<>1 -1 f
  d v<a1 -1 (Vx:((x@α)>trans(x)))
  d vcvc:.Emp,.Ee -4 -1
  d vc:strans,<<.<>2 -1
  d u<a4 -1 # #
  d v>u<a4 # $x ($x@#)>trans($x) x x
  d v.t -1 -2
  d <a4 -1 #nf($α,$x)
  m stransUnion
  ```
  </details>

<a id="sEmp2"></a>
- 105. sEmp2:(∃\$x:(∃\$y:\$1))
  条件: (∀\$x:(∀\$y:(\$0→\$1))) , (∃\$x:(∃\$y:\$0))
  <details>
  <summary><b>证明过程</b></summary>

  ```
  hyp (V$x:(V$y:($0>$1)))
  hyp (E$x:(E$y:$0))
  d vv<.a30 0
  d v<a5 -1
  d <a5 -1
  d <.a30 -1
  d ::.nVVn,<.<>1,.t -1
  d mp -1 1
  d :.nVVn,<<.<>2 -1
  m sEmp2
  ```
  </details>

<a id="sordUnion"></a>
- 106. sordUnion:(∀\$x:((\$x∈#nf(\$α,\$x))→ord(\$x)))→ord(Union(#nf(\$α,\$x)))
  <details>
  <summary><b>证明过程</b></summary>

  ```
  d v.i a (Vx:((x@a)>ord(x)))
  d vcvc::sord,<<.<>1,.&1 -1 #1 #2
  d vc<stransUnion -1
  d vc:<a6,<a6 -3 x y
  d vcvv:<a6,<a6 -1 q p
  d vcvvvv<a4 -1 q
  d vcvvvv<a1 -1 ((p@a)&(x@p))&((q@a)&(y@q))
  d vvvvv.i a x y q p ((p@a)&(x@p))&((q@a)&(y@q))
  d v<a1 -1 (Vx:((x@a)>ord(x)))
  d vcvvvvc:#::.&2,.&1,mp -3 -1
  d vcvvvvc::sord,<<.<>1,.&1 -1 #1 #2
  d vcvvvvc::strans,<<.<>1,.Ve -1 p
  d vvvvvc:.&1,.&2 -5
  d v<a1 -1 (Vx:((x@a)>ord(x)))
  d vcvvvvc:#:<a1,c<::d<,<<.<>1,.Ve -3 -1
  d vcvvvvc:#:<a1,c:#::.&2,.&2,.& -1 -7
  d vcvvvvc:#:::::sord,<<.<>1,.&2,.Ve,.Ve,.t -1 -7
  d vvvvvc::.&1,.&2,<:a8,.cs -10 p q 0
  d vvvvvc:#:::.&2,.&2,<a1,c.& -1 -11
  d v<a1 -1 (Vx:((x@a)>ord(x)))
  d vcvvvvc:#:::::sord,<<.<>1,.&2,.Ve,.Ve,.t -1 -11
  d vcvvvv<a4 -17 p
  d vcvvvv<a1 -1 ((p@a)&(x@p))&((q@a)&(y@q))
  d vcvvvvc:#::.&1,.&1,mp -1 -15
  d vcvvvvc::sord,<<.<>1,.&1 -1 #1 #2
  d vcvvvvc::strans,<<.<>1,.Ve -1 q
  d vvvvvc:.&2,.&2 -19
  d v<a1 -1 (Vx:((x@a)>ord(x)))
  d vcvvvvc:#:<a1,c<::d<,<<.<>1,.Ve -3 -1
  d vcvvvvc:::.&1,.&2,<a1,c.& -21 -1
  d vcvvvvc:#:::::sord,<<.<>1,.&2,.Ve,.Ve,.t -1 -7
  d vcvvvvc<<sordtri -8 -22
  d vcvvvvc<:.|m,.|m -16 -12 -2 -1
  d vcvv<a1 -1 (x@Union(a))&(y@Union(a))
  d vvv.i a x y (x@Union(a))&(y@Union(a))
  d vvvc:dUnion:.&1,<<.<>1 -1 p
  d vvvc:dUnion:.&2,<<.<>1 -2 q
  d vvvc:.Enf&:.&,<<.<>2 -2 -1
  d vvvc::v.E&nf,.<>rE,<<.<>2 -1
  d v<a1 -1 (Vx:((x@a)>ord(x)))
  d vcvvc:sEmp2,.Ee -7 -1
  d vcvvc.Ee -1
  d vc:sord:.&,<<.<>2 -40 -1
  d u<a4 -1 # #
  d v>u<a4 # $x ($x@#)>ord($x) x x
  d v.t -1 -2
  d <a4 -1 #nf($α,$x)
  m sordUnion
  ```
  </details>

<a id="sordnEOrd"></a>
- 107. sordnEOrd:¬(∃#nf(\$Ord,\$α):(∀\$α:(ord(\$α)↔(\$α∈#nf(\$Ord,\$α)))))
  <details>
  <summary><b>证明过程</b></summary>

  ```
  d vdUnion Ord Union(Ord) O Ord
  d v<a1 -1 (Vα:(ord(α)<>(α@Ord)))
  d v.Erp Ord (O@Ord)&(Union(Ord)@O) O S(Union(Ord))
  d v<a1 -1 (Vα:(ord(α)<>(α@Ord)))
  d v.i Ord (Vα:(ord(α)<>(α@Ord)))
  d vc<a4 -1 S(Union(Ord))
  d vc:v<.<>2,<sordUnion -2
  d vc<sordS -1
  d vc<<.<>1 -3 -1
  d vc:#::#:::a7:dS,.=r@::dU:::d{.}:a7,<<.<>2,.|2,<<.<>2,<<.<>2,.&,mp -6 -1
  d vc<<.<>2 -9 -1
  d vc:#:sn@self,.m -1 ~(Vα:(ord(α)<>(α@Ord)))
  d v:<.a30,<.mn -1
  d :.nEVn,<<.<>2 -1
  d :::v.Vcn<>,.<>rE,.<>rn,<<.<>1 -1 #α
  d ::.Ecn<>,.<>rn,<<.<>1 -1 #Ord
  d :::v.Vcn<>,.<>rE,.<>rn,<<.<>1 -1 $α
  d ::.Ecn<>,.<>rn,<<.<>1 -1 #nf($Ord,$α)
  m sordnEOrd
  ```
  </details>

<a id="storel_Pr2"></a>
- 108. storel_Pr2:(\$c∈torel(\$r))→(Pr2(\$c)∈range(\$r))
  <details>
  <summary><b>证明过程</b></summary>

  ```
  d vv:srange,<:.<>i,<:a8,.cs c r Pr2(c)@range(r) r a -1
  d vv:#:d{|@},.<>t -1
  d vv<a1 -1 c@torel(r)
  d vv.Erp c r (a@torel(r))&(Pr2(a)=Pr2(c)) a c
  d vv<a1 -1 c@torel(r)
  d vv.i c r c@torel(r)
  d vvc:#::#:a7,.&,mp -2 -1
  d vvc<<.<>2 -5 -1
  d u<a4 -1 # #
  d v<a4 -1 $r
  d <a4 -1 $c
  m storel_Pr2
  ```
  </details>

<a id="sord_min"></a>
- 109. sord_min:(¬(#nf(\$𝒜,\$α,\$β)={})∧(∀\$α:((\$α∈#nf(\$𝒜,\$α,\$β))→ord(\$α))))→((ord_min(#nf(\$𝒜,\$α,\$β))∈#nf(\$𝒜,\$α,\$β))∧(∀\$β:((\$β∈#nf(\$𝒜,\$α,\$β))→(ord_min(#nf(\$𝒜,\$α,\$β))<\$β))))
  <details>
  <summary><b>证明过程</b></summary>

  ```
  d vv.i A y (y@A)&((yIA)={})
  d v<a1 -1 ~(A={})&(Vα:((α@A)>ord(α)))
  d v.i A ~(A={})&(Vα:((α@A)>ord(α)))
  d vc<a6 -1 y
  d vcv<a6 -1 β
  d vcvv:.&2,<a4 -1 y
  d vcv<a1 -1 (y@A)&((yIA)={})
  d vvc<a6 -7 β
  d v<a1 -1 ~(A={})&(Vα:((α@A)>ord(α)))
  d vcvcv:#:.&1,mp -3 -1
  d vcvcv<a1 -1 β@A
  d vcvv:.&2,<a4 -7 β
  d vcvv<a1 -1 β@A
  d vvv.i A y β β@A
  d v<a1 -1 ~(A={})&(Vα:((α@A)>ord(α)))
  d vcvvcmp -3 -1
  d vcv<a1 -1 (y@A)&((yIA)={})
  d vcvcvc<<sordtri -7 -1
  d vvcv<a1 -11 β@A
  d vvvc<:>>:dI:.&,<<.<>2,.cs -6 y
  d vv<a1 -1 (y@A)&((yIA)={})
  d vvcvc:.&2,<<a8 -3 -1 0
  d vvcvc::c:#::d{},<a4,.m,<.a30,<.mn -1
  d v<a1 -1 ~(A={})&(Vα:((α@A)>ord(α)))
  d vcvcvc<:d|:.|s,<<.<>1 -7 -1
  d vcvcvc:<<sord<@|=,<<.<>2 -15 -9 -1
  d vcvc:.&1,.& -25 -1
  d v.areg A
  d v<a4 -1 A
  d v<a1 -1 ~(A={})&(Vα:((α@A)>ord(α)))
  d vc:#:.&1,mp -1 -28
  d vc.Emp -5 -1
  d v:.Enf>,<<.<>2 -1
  d <dford_min -1
  d u<a4 -1 #A #A
  d v:::.<>i:.Vcn<>,.<>r&::.<>i:.Vcn<>,.<>r&,.<>r>,<<.<>1 -1 #α #β
  d v:::.<>i:.Vcn<>,.<>r&::.<>i:.Vcn<>,.<>r&,.<>r>,<<.<>1 -1 $α $β
  d <a4 -1 #nf($𝒜,$α,$β)
  m sord_min
  ```
  </details>

<a id="senum_stop"></a>
- 110. senum_stop:(∃x:((ord(x)∧(apply(enumeration(A,x),x)=A))∧(∀y:((y∈x)→¬(apply(enumeration(A,y),y)=A)))))
  <details>
  <summary><b>证明过程</b></summary>

  ```
  d v.i T (Vx:((x@T)<>(Ey:((y@{y@A|(Ex:(ord(x)&(apply(enumeration(A,x),x)=y)))})&(ord(x)&(apply(enumeration(A,x),x)=y))))))
  d vc<a6 -1 α
  d vcv<a4 -1 α
  d vcv<a1 -1 ord(α)
  d <a1 -1 (Vx:(ord(x)>~(apply(enumeration(A,x),x)=A)))
  d vv.Erp T α (y@{y@A|(Ex:(ord(x)&(apply(enumeration(A,x),x)=y)))})&(ord(α)&(apply(enumeration(A,α),α)=y)) y apply(enumeration(A,α),α)
  d vv<a1 -1 ord(α)
  d <a1 -1 (Vx:(ord(x)>~(apply(enumeration(A,x),x)=A)))
  d vv:v:d{@|},<.<>2,<a4 T α y y apply(enumeration(A,α),α) A (Ex:(ord(x)&(apply(enumeration(A,x),x)=y)))
  d vv<a1 -1 ord(α)
  d <a1 -1 (Vx:(ord(x)>~(apply(enumeration(A,x),x)=A)))
  d vv:v:::a7:d\,.=r@:d{@|},.<>t,<.<>1,<a4 T α # # apply(enumeration(A,α),α) A image(enumeration(A,α),α)
  d vv<a1 -1 ord(α)
  d <a1 -1 (Vx:(ord(x)>~(apply(enumeration(A,x),x)=A)))
  d vv:dvenum,.Ve T α
  d vv:v<a4,<a4 -1 enumeration(A,α) α
  d vv<a1 -1 ord(α)
  d vv.i T α ord(α)
  d vvc<senumeration -1 A
  d vvc<<.<>1 -3 -1
  d vvc:.&2,<a4 -1 α
  d vvc:#:::a7:dS,.=r@::dU:::d{.}:a7,<<.<>2,.|2,<<.<>2,<<.<>2,mp -1
  d <a1 -1 (Vx:(ord(x)>~(apply(enumeration(A,x),x)=A)))
  d .i (Vx:(ord(x)>~(apply(enumeration(A,x),x)=A)))
  d c<a6 -1 T
  d cv<a6 -1 α
  d cvv<a4 -1 α
  d cvv<a1 -1 ord(α)
  d <a1 -11 (Vx:(ord(x)>~(apply(enumeration(A,x),x)=A)))
  d cvvcmp -2 -1
  d cvvc:.&1,<<.a30 -8 -1
  d cvvc:.&2,mp -9 -1
  d cvvc<:schoice,.&2 -2
  d cvvc::#:a7,.=r@,<<.<>2 -2 -1
  d cvvc:mp,.&1 -21 -1
  d vv.Erp T α ord(x)&(apply(enumeration(A,x),x)=apply(enumeration(A,α),α)) x α
  d vv<a1 -1 ord(α)
  d vvc:#::#:a7,.&,mp -1 -20
  d <a1 -1 (Vx:(ord(x)>~(apply(enumeration(A,x),x)=A)))
  d cvvc:#:.&,mp -29 -5 -1
  d cvvc:#::#::#:a7,.&,.&,mp -33 -1 -12
  d cv<a1 -1 (Vx:((x@T)<>(Ey:((y@{y@A|(Ex:(ord(x)&(apply(enumeration(A,x),x)=y)))})&(ord(x)&(apply(enumeration(A,x),x)=y))))))
  d cvcvc<<.<>2 -38 -1
  d vcv<a4 -42 α
  d vcv<a1 -1 α@T
  d vv.i T α α@T
  d v<a1 -1 (Vx:((x@T)<>(Ey:((y@{y@A|(Ex:(ord(x)&(apply(enumeration(A,x),x)=y)))})&(ord(x)&(apply(enumeration(A,x),x)=y))))))
  d vcvc<<.<>1 -3 -1
  d vcvc:e:.&2,.&1,.Ee -1
  d <a1 -1 (Vx:(ord(x)>~(apply(enumeration(A,x),x)=A)))
  d cvc:v.<>,.Ei -8 -1 T
  d cvc:#:sordnEOrd,.m -1 ~(Vx:(ord(x)>~(apply(enumeration(A,x),x)=A)))
  d vsarepl@ # y T # x ord(x)&(apply(enumeration(A,x),x)=y)
  d <a4 -1 {y@A|(Ex:(ord(x)&(apply(enumeration(A,x),x)=y)))}
  d <a1 -1 (Vx:(ord(x)>~(apply(enumeration(A,x),x)=A)))
  d vdE! y x x' ord(x)&(apply(enumeration(A,x),x)=y)
  d v<a1 -1 y@{y@A|(Ex:(ord(x)&(apply(enumeration(A,x),x)=y)))}
  d <a1 -1 (Vx:(ord(x)>~(apply(enumeration(A,x),x)=A)))
  d v.i y y@{y@A|(Ex:(ord(x)&(apply(enumeration(A,x),x)=y)))}
  d vc:d{@|},<<.<>1 -1
  d <a1 -1 (Vx:(ord(x)>~(apply(enumeration(A,x),x)=A)))
  d c<a6 -38 y
  d cv:<a6,<a6 -1 x x'
  d cvvv:<a6,<a6 -1 x₁ x₂
  d vvvvv.i y x x' x₁ x₂ apply(enumeration(A,x₁),x₁)=apply(enumeration(A,x₂),x₂)
  d <a1 -1 (Vx:(ord(x)>~(apply(enumeration(A,x),x)=A)))
  d cvvvvvc<a1 -1 ~(x₁=x₂)
  d cvvvvv<a1 -1 ord(x₂)
  d cvvvvv<a1 -1 ord(x₁)
  d vvvvvvvvv>senum_apply= y x x' x₁ x₂ f g x y
  d <a1 -1 (Vx:(ord(x)>~(apply(enumeration(A,x),x)=A)))
  d cvvvvv:v:v:v<a4,<a4,<a4,<a4 -1 x₂ x₁ enumeration(A,x₂) enumeration(A,x₁)
  d cvvvvv<a1 -1 ~(x₁=x₂)
  d cvvvvv<a1 -1 apply(enumeration(A,x₁),x₁)=apply(enumeration(A,x₂),x₂)
  d cvvvvv<a1 -1 ord(x₂)
  d cvvvvv<a1 -1 ord(x₁)
  d vvvvv.i y x x' x₁ x₂ ord(x₁)
  d <a1 -1 (Vx:(ord(x)>~(apply(enumeration(A,x),x)=A)))
  d cvvvvvc<a1 -1 ~(x₁=x₂)
  d cvvvvvc<a1 -1 apply(enumeration(A,x₁),x₁)=apply(enumeration(A,x₂),x₂)
  d cvvvvvc<a1 -1 ord(x₂)
  d cvvvvvc<a1 -4 ord(x₂)
  d vvvvv.i y x x' x₁ x₂ ord(x₂)
  d <a1 -1 (Vx:(ord(x)>~(apply(enumeration(A,x),x)=A)))
  d cvvvvv<a1 -1 ord(x₁)
  d cvvvvvcc<<sordtri -4 -1
  d cvvvvvcc<:>:.|1,.|2:>.|1:>:.|2,.|2,:.|m,.|m -1
  d cvvvvvcc<a1 -1 ~(x₁=x₂)
  d vvvvv.i y x x' x₁ x₂ ~(x₁=x₂)
  d <a1 -1 (Vx:(ord(x)>~(apply(enumeration(A,x),x)=A)))
  d cvvvvv<a1 -1 ord(x₂)
  d cvvvvv<a1 -1 ord(x₁)
  d cvvvvvccc<:d|,<<.<>1 -5 -1
  d cvvvvvcc<a1 -1 apply(enumeration(A,x₁),x₁)=apply(enumeration(A,x₂),x₂)
  d cvvvvv<a1 -29 ord(x₂)
  d cvvvvv<a1 -1 ord(x₁)
  d cvvvvvc<senumeration -13 A
  d cvvvvv<a1 -1 ord(x₁)
  d cvvvvvc<senumeration -21 A
  d cvvvvvc<a1 -1 ord(x₂)
  d cvvvvv:v:v:v<a4,<a4,<a4,<a4 -30 x₁ x₂ enumeration(A,x₁) enumeration(A,x₂)
  d cvvvvv<a1 -1 ord(x₂)
  d cvvvvv<a1 -1 ord(x₁)
  d cvvvvvcc:::>.&:<a1,c.&:<a1,c.&,.t -19 -6 -4 -1
  d cvvvvvccc<a4 -1 x₁
  d cvvvvvccc:#:::a7:dS,.=r@::dU:::d{.}:a7,<<.<>2,.|2,<<.<>2,<<.<>2,mp -1
  d vvvvv:dvenum,.Ve y x x' x₁ x₂
  d <a1 -1 (Vx:(ord(x)>~(apply(enumeration(A,x),x)=A)))
  d cvvvvv:v<a4,<a4 -1 enumeration(A,x₂) x₂
  d cvvvvv<a1 -1 ord(x₂)
  d cvvvvvc<<.<>1 -1 -14
  d vvvvv::d<:s<S,<<.<>1,<a4 y x x' x₁ x₂ x₁ x₂ #
  d <a1 -1 (Vx:(ord(x)>~(apply(enumeration(A,x),x)=A)))
  d cvvvvv<a1 -1 ord(x₂)
  d cvvvvvc::::sfuncon:.&1,<<.<>1,.&2,.=s,<<a8 -4 -1 0
  d cvvvvvcc<sapply -1
  d vvvvv:v:::a7:storel,.=r@:d{@|},.<>t,<.<>2,<a4 y x x' x₁ x₂ # # (x₁,apply(enumeration(A,x₂),x₁)) enumeration(A,x₂)
  d <a1 -1 (Vx:(ord(x)>~(apply(enumeration(A,x),x)=A)))
  d cvvvvv<a1 -1 ord(x₂)
  d cvvvvvc:c:#:sispair_pair,.&,.t -4 -1
  d vvvvv::sPr1:a7,.=r@,<.<>1 y x x' x₁ x₂ x₁ x₂ apply(enumeration(A,x₂),x₁)
  d <a1 -1 (Vx:(ord(x)>~(apply(enumeration(A,x),x)=A)))
  d cvvvvv<a1 -1 ord(x₂)
  d vvvvv:v:::a7:srestr,.=r@:d{@|},.<>t,<.<>2,<a4 y x x' x₁ x₂ # # (x₁,apply(enumeration(A,x₂),x₁)) enumeration(A,x₂) x₂
  d <a1 -1 (Vx:(ord(x)>~(apply(enumeration(A,x),x)=A)))
  d cvvvvv<a1 -1 ord(x₂)
  d cvvvvvc:c.&,.t -7 -4 -1
  d vvvvv:v:::a7:storel,.=r@:d{@|},.<>t,<.<>2,<a4 y x x' x₁ x₂ # # (x₁,apply(enumeration(A,x₂),x₁)) restr(enumeration(A,x₂),x₂)
  d <a1 -1 (Vx:(ord(x)>~(apply(enumeration(A,x),x)=A)))
  d cvvvvv<a1 -1 ord(x₂)
  d cvvvvvc:c:#:sispair_pair,.&,.t -4 -1
  d cvvvvvcc::sPr2:a7,.=r@:<storel_Pr2,<<.<>2 -1
  d cvvvvvcc::a7:simage,.=r@,<<.<>2 -1
  d cvvvvv<a1 -1 ord(x₁)
  d cvvvvvccc<<a8 -29 -1 0
  d cvvvvvccc<:a8,.cs -1 apply(enumeration(A,x₁),x₁) apply(enumeration(A,x₂),x₂) 0
  d vvvvv:v:::a7:d\,.=r@:d{@|},.<>t,<.<>1,<a4 y x x' x₁ x₂ # # apply(enumeration(A,x₂),x₂) A image(enumeration(A,x₂),x₂)
  d <a1 -1 (Vx:(ord(x)>~(apply(enumeration(A,x),x)=A)))
  d cvvvvv<a1 -1 ord(x₂)
  d cvvvvvc:.&2,<a4 -29 x₂
  d vvvvv::a7:dS,.=r@::dU:::d{.}:a7,<<.<>2,.|2,<<.<>2,<<.<>2 y x x' x₁ x₂ x₂
  d <a1 -1 (Vx:(ord(x)>~(apply(enumeration(A,x),x)=A)))
  d cvvvvv<a1 -1 ord(x₂)
  d cvvvvvcmp -4 -1
  d cvvvvv<a4 -81 x₂
  d cvvvvv<a1 -1 ord(x₂)
  d cvvvvvcmp -1 -63
  d cvvvvvc:.&1,<<.a30 -4 -1
  d cvvvvvc:.&2,mp -5 -1
  d cvvvvvc<:schoice,.&2 -2
  d cvvvvvc:.=s,<<a8 -2 -1 0
  d cvvvvvcmp -13 -1
  d cvvvvvc.&2 -1
  d cvvvvv<a1 -1 ord(x₁)
  d cvvvvvcc:#::<a1,<a1,c::c.m,<.a30,<.mn -19 -1
  d cvvvvvcc<a1 -1 apply(enumeration(A,x₁),x₁)=apply(enumeration(A,x₂),x₂)
  d cvvvvvccc:::<a1,c.m,<.a30,<.mn -61 -1
  d cvvvvvccc<a1 -1 ~(x₁=x₂)
  d cvvvvvcccc<:d|,<<.<>1 -65 -1
  d cvvvvvc<a1 -61 ~(x₁=x₂)
  d cvvvvvc<a1 -1 apply(enumeration(A,x₁),x₁)=apply(enumeration(A,x₂),x₂)
  d cvvvvvc<a1 -1 ord(x₂)
  d cvvvvvc<a1 -66 ~(x₁=x₂)
  d cvvvvvc<a1 -1 apply(enumeration(A,x₁),x₁)=apply(enumeration(A,x₂),x₂)
  d cvvvvv<a1 -1 ord(x₁)
  d cvvvvvcccc:#:::.&,.&,.&,mp -90 -85 -7 -4 -1
  d cvvvvvcccc<a4 -1 x₂
  d cvvvvv<a1 -26 ~(x₁=x₂)
  d cvvvvv<a1 -1 apply(enumeration(A,x₁),x₁)=apply(enumeration(A,x₂),x₂)
  d cvvvvv<a1 -1 ord(x₂)
  d cvvvvv<a1 -1 ord(x₁)
  d cvvvvvccccmp -5 -1
  d vvvvv:v:::a7:storel,.=r@:d{@|},.<>t,<.<>2,<a4 y x x' x₁ x₂ # # (x₂,apply(enumeration(A,x₁),x₂)) restr(enumeration(A,x₁),x₁)
  d <a1 -1 (Vx:(ord(x)>~(apply(enumeration(A,x),x)=A)))
  d cvvvvv<a1 -1 ~(x₁=x₂)
  d cvvvvv<a1 -1 apply(enumeration(A,x₁),x₁)=apply(enumeration(A,x₂),x₂)
  d cvvvvv<a1 -1 ord(x₂)
  d cvvvvv<a1 -1 ord(x₁)
  d vvvvv:v:::a7:srestr,.=r@:d{@|},.<>t,<.<>2,<a4 y x x' x₁ x₂ # # (x₂,apply(enumeration(A,x₁),x₂)) enumeration(A,x₁) x₁
  d <a1 -1 (Vx:(ord(x)>~(apply(enumeration(A,x),x)=A)))
  d cvvvvv<a1 -1 ~(x₁=x₂)
  d cvvvvv<a1 -1 apply(enumeration(A,x₁),x₁)=apply(enumeration(A,x₂),x₂)
  d cvvvvv<a1 -1 ord(x₂)
  d cvvvvv<a1 -1 ord(x₁)
  d vvvvv:v:::a7:storel,.=r@:d{@|},.<>t,<.<>2,<a4 y x x' x₁ x₂ # # (x₂,apply(enumeration(A,x₁),x₂)) enumeration(A,x₁)
  d <a1 -1 (Vx:(ord(x)>~(apply(enumeration(A,x),x)=A)))
  d cvvvvv<a1 -1 ~(x₁=x₂)
  d cvvvvv<a1 -1 apply(enumeration(A,x₁),x₁)=apply(enumeration(A,x₂),x₂)
  d cvvvvv<a1 -1 ord(x₂)
  d cvvvvv<a1 -1 ord(x₁)
  d cvvvvv:v<a4,<a4 -83 enumeration(A,x₁) x₁
  d cvvvvv<a1 -1 ord(x₁)
  d cvvvvvc<<.<>1 -1 -94
  d cvvvvvc<a1 -1 ~(x₁=x₂)
  d cvvvvvc<a1 -1 apply(enumeration(A,x₁),x₁)=apply(enumeration(A,x₂),x₂)
  d cvvvvvc<a1 -1 ord(x₂)
  d cvvvvvcccc<::d<:s<S,<<.<>1,<a4 -38 #
  d cvvvvvcccc::::sfuncon:.&1,<<.<>1,.&2,.=s,<<a8 -2 -1 0
  d cvvvvvcccc<sapply -1
  d cvvvvvcccc:#::#:sispair_pair,.&,mp -10 -1
  d cvvvvvcccc::sPr1:a7,.=r@,<<.<>1 -42 apply(enumeration(A,x₁),x₂)
  d cvvvvvcccc:#:.&,mp -18 -2 -1
  d cvvvvvcccc:#::#:sispair_pair,.&,mp -25 -1
  d cvvvvvcccc::sPr2:a7,.=r@:<storel_Pr2,<<.<>2 -1
  d cvvvvvcccc::a7:simage,.=r@,<<.<>2 -1
  d cvvvvvcccc<<a8 -34 -1 0
  d cvvvvvcccc<::>.=s:a8,.t,.cs -1 apply(enumeration(A,x₁),x₁) apply(enumeration(A,x₂),x₂) 0
  d vvvvv:v:::a7:d\,.=r@:d{@|},.<>t,<.<>1,<a4 y x x' x₁ x₂ # # apply(enumeration(A,x₁),x₁) A image(enumeration(A,x₁),x₁)
  d <a1 -1 (Vx:(ord(x)>~(apply(enumeration(A,x),x)=A)))
  d cvvvvv<a1 -1 ord(x₁)
  d cvvvvvc:.&2,<a4 -18 x₁
  d vvvvv::a7:dS,.=r@::dU:::d{.}:a7,<<.<>2,.|2,<<.<>2,<<.<>2 y x x' x₁ x₂ x₁
  d <a1 -1 (Vx:(ord(x)>~(apply(enumeration(A,x),x)=A)))
  d cvvvvv<a1 -1 ord(x₁)
  d cvvvvvcmp -4 -1
  d cvvvvv<a4 -152 x₁
  d cvvvvv<a1 -1 ord(x₁)
  d cvvvvvcmp -1 -140
  d cvvvvvc:.&1,<<.a30 -4 -1
  d cvvvvvc:.&2,mp -5 -1
  d cvvvvvc<:schoice,.&2 -2
  d cvvvvvc:.=s,<<a8 -2 -1 0
  d cvvvvvcmp -13 -1
  d cvvvvvc.&2 -1
  d cvvvvvc<a1 -1 ~(x₁=x₂)
  d cvvvvvc<a1 -1 apply(enumeration(A,x₁),x₁)=apply(enumeration(A,x₂),x₂)
  d cvvvvvc<a1 -1 ord(x₂)
  d cvvvvvcccc:::#:<a1,c.m,<.a30,<.mn -21 -1
  d cvvvvvcccc.m -160 -1 x₁=x₂
  d cvvvvvccc<.mn -1
  d cvvv:v<a4,<a4 -1 x' x
  d cvvv<a1 -1 (ord(x)&(apply(enumeration(A,x),x)=y))&(ord(x')&(apply(enumeration(A,x'),x')=y))
  d vvv.i y x x' (ord(x)&(apply(enumeration(A,x),x)=y))&(ord(x')&(apply(enumeration(A,x'),x')=y))
  d vvvc:.&1,.&1 -1
  d <a1 -1 (Vx:(ord(x)>~(apply(enumeration(A,x),x)=A)))
  d vvvc:.&2,.&1 -3
  d <a1 -1 (Vx:(ord(x)>~(apply(enumeration(A,x),x)=A)))
  d vvvc:.&1,.&2 -5
  d vvvc:.&2,.&2 -6
  d vvvc:#:.=s,.=t -2 -1
  d <a1 -1 (Vx:(ord(x)>~(apply(enumeration(A,x),x)=A)))
  d cvvvc::mp,mp,mp -10 -7 -5 -1
  d cv<a1 -1 y@{y@A|(Ex:(ord(x)&(apply(enumeration(A,x),x)=y)))}
  d cvc:#::.&2,.&,<<.<>2 -186 -183 -1
  d cmp -190 -1
  d c:.Emp,.Ee -194 -1
  d :<.a30,<.mn -1
  d :.nVEn,<<.<>1 -1
  d ::vd&,.<>rE,<<.<>2 -1
  d v.Erp x (ord(x)&(apply(enumeration(A,x),x)=A))&(Vy:((y@x)>~(apply(enumeration(A,y),y)=A))) x ord_min({θ@S(x)|(ord(θ)&(apply(enumeration(A,θ),θ)=A))})
  d v<a1 -1 ord(x)&(apply(enumeration(A,x),x)=A)
  d vvd{@|} x θ θ S(x) ord(θ)&(apply(enumeration(A,θ),θ)=A)
  d v<a4 -1 ord_min({θ@S(x)|(ord(θ)&(apply(enumeration(A,θ),θ)=A))})
  d v<a1 -1 ord(x)&(apply(enumeration(A,x),x)=A)
  d v<a4 -3 x
  d v<a1 -1 ord(x)&(apply(enumeration(A,x),x)=A)
  d v.i x ord(x)&(apply(enumeration(A,x),x)=A)
  d vc:#::::a7:dS,.=r@::dU:::d{.}:a7,<<.<>2,.|2,<<.<>2,<<.<>2,.&,<<.<>2 -2 -1
  d vcs=n{} -1
  d vv>::<<.<>1,.&2,.&1 -8
  d v<a1 -1 ord(x)&(apply(enumeration(A,x),x)=A)
  d vc:.&,<sord_min -3 -1 #
  d vc:#:.&1,<<.<>1 -9 -1
  d vc.&2 -1
  d vvvd{@|} x y θ θ S(x) ord(θ)&(apply(enumeration(A,θ),θ)=A)
  d vv<a4 -1 x
  d v<a1 -1 ord(x)&(apply(enumeration(A,x),x)=A)
  d vc<a6 -11 y
  d vcv:#::::a7:dS,.=r@::dU:::d{.}:a7,<<.<>2,.|2,<<.<>2,<<.<>2,.&,<<.<>2 -2 -1
  d vcvs=n{} -1
  d vvv>::<<.<>1,.&2,.&1 -6
  d v<a1 -1 ord(x)&(apply(enumeration(A,x),x)=A)
  d vcv:.&,<sord_min -3 -1 𝒜
  d vcv:.&2,<a4 -1 y
  d vcv<a1 -1 apply(enumeration(A,y),y)=A
  d vcv<a1 -1 y@ord_min({θ@S(x)|(ord(θ)&(apply(enumeration(A,θ),θ)=A))})
  d vv<a4 -12 y
  d vv<a1 -1 apply(enumeration(A,y),y)=A
  d vv<a1 -1 y@ord_min({θ@S(x)|(ord(θ)&(apply(enumeration(A,θ),θ)=A))})
  d v<a1 -1 ord(x)&(apply(enumeration(A,x),x)=A)
  d vcv<a1 -13 y@ord_min({θ@S(x)|(ord(θ)&(apply(enumeration(A,θ),θ)=A))})
  d vv<a4 -17 ord_min({θ@S(x)|(ord(θ)&(apply(enumeration(A,θ),θ)=A))})
  d v<a1 -1 ord(x)&(apply(enumeration(A,x),x)=A)
  d vcv:#:.&1,<<.<>1 -1 -11
  d vcv.&1 -1
  d vcv<a1 -1 y@ord_min({θ@S(x)|(ord(θ)&(apply(enumeration(A,θ),θ)=A))})
  d vv.i x y y@ord_min({θ@S(x)|(ord(θ)&(apply(enumeration(A,θ),θ)=A))})
  d v<a1 -1 ord(x)&(apply(enumeration(A,x),x)=A)
  d vcvc:::sord::.&1,<sordS,<<.<>1,.&1,<<<strans@t -8 -3 -1 #1 #2
  d vcvc<a1 -1 apply(enumeration(A,y),y)=A
  d vcv:.&2,.&1 -7
  d vcv<a1 -1 y@ord_min({θ@S(x)|(ord(θ)&(apply(enumeration(A,θ),θ)=A))})
  d vcvc<<sord@ord -1 -5
  d vcvc<a1 -1 apply(enumeration(A,y),y)=A
  d vv.i x y apply(enumeration(A,y),y)=A
  d vv<a1 -1 y@ord_min({θ@S(x)|(ord(θ)&(apply(enumeration(A,θ),θ)=A))})
  d v<a1 -1 ord(x)&(apply(enumeration(A,x),x)=A)
  d vcvcc:#::#:.&,.&,<<.<>2 -18 -8 -4 -1
  d vcvccmp -23 -1
  d vvc<a1 -13 apply(enumeration(A,y),y)=A
  d v<a1 -1 ord(x)&(apply(enumeration(A,x),x)=A)
  d vcvcc<::d<,<<.<>1,<a4 -3 -1 #
  d vcvcc:#:sn@self,.m -1 ~(apply(enumeration(A,y),y)=A)
  d vcvc:<.a30,<.mn -1
  d vc:#:.&,mp -54 -41 -1
  d :.Emp,.Ee -1 -57
  m senum_stop
  ```
  </details>

<a id="srange&lt;&gt;"></a>
- 111. srange<>:(#nf(\$x,\$y)∈range(#nf(\$r,\$y)))↔(∃\$y:((\$y,#nf(\$x,\$y))∈torel(#nf(\$r,\$y))))
  <details>
  <summary><b>证明过程</b></summary>

  ```
  d vvv.Erp x r P (y,x)@torel(r) y Pr1(P)
  d vvv<a1 -1 (P@torel(r))&(Pr2(P)=x)
  d vvvv:::a7:storel,.=r@:d{@|},.<>t,<.<>2 x r P P P r
  d vvv<a4 -1 (Pr1(P),x)
  d vvv<a1 -1 (P@torel(r))&(Pr2(P)=x)
  d vvv.i x r P (P@torel(r))&(Pr2(P)=x)
  d vvvc:::a7:storel,.=r@:d{@|},.<>t:.&1,<<.<>1 -1
  d vvvc::sispair:.&2,<<.<>1,<d()pr -1 #1 #2
  d vvvc:.&2,<<a8 -3 -1 0
  d vvvc::#:a7,.=r@:.&1,<<.<>1 -1 -3
  d vvvc:#::#:sispair_pair,.&,mp -6 -1
  d vvvcmp -10 -1
  d vv<a1 -1 x@range(r)
  d vv.i x r x@range(r)
  d vvc:::a7:srange,.=r@:d{|@},.<>t,<<.<>1 -1 P
  d vvc:.Emp,.Ee -3 -1
  d vvv.i x r y (y,x)@torel(r)
  d vvvc::sPr2:a7,.=r@:<storel_Pr2,<<.<>2 -1
  d vv:.V>nf,<<.<>1 -1
  d vv.<> -4 -1
  d u<a4 -1 #x #x
  d vu<a4 -1 #r #r
  d vv:#:.Ecn<>,.<>t -1 #y
  d vv:#:.Ecn<>,.<>t -1 $y
  d v<a4 -1 #nf($r,$y)
  d <a4 -1 #nf($x,$y)
  m srange<>
  ```
  </details>

<a id="srelinv"></a>
- 112. srelinv:relinv(\$r)={(Pr2(\$c),Pr1(\$c))|\$c∈torel(\$r)}
  <details>
  <summary><b>证明过程</b></summary>

  ```
  d v.Erp r f={(Pr2(c),Pr1(c))|c@torel(r)} f {(Pr2(c),Pr1(c))|c@torel(r)}
  d :v:#:a7,mp,<dfrelinv -1
  d u<a4 -1 # #
  d v::a7:s{|@}cn,.=r=,<<.<>1 -1 #c
  d v::a7:s{|@}cn,.=r=,<<.<>1 -1 $c
  d <a4 -1 $r
  m srelinv
  ```
  </details>

<a id="s()="></a>
- 113. s()=:((\$a1,\$b1)=(\$a2,\$b2))↔((\$a1=\$a2)∧(\$b1=\$b2))
  <details>
  <summary><b>证明过程</b></summary>

  ```
  d >s()1 $a1 $b1 $a2 $b2
  d >s()2 $a1 $b1 $a2 $b2
  d c.& -2 -1
  d >>s=r() $a1 $a2 $b1 $b2
  d .&m2 -1
  d .<> -3 -1
  m s()=
  ```
  </details>

<a id="srelinv@"></a>
- 114. srelinv@:((\$x,\$y)∈\$r)↔((\$y,\$x)∈relinv(\$r))
  <details>
  <summary><b>证明过程</b></summary>

  ```
  d vvv.Erp x y r (P@torel(r))&((Pr2(P),Pr1(P))=(y,x)) P (x,y)
  d vvv<a1 -1 (x,y)@r
  d vvvv::a7:storel,.=r@:d{@|},.<>t x y r P P r
  d vvv<a4 -1 (x,y)
  d vvv<a1 -1 (x,y)@r
  d vvv.i x y r (x,y)@r
  d vvvc:#::#:sispair_pair,.&,<<.<>2 -2 -1
  d vvvc:#::#:::sPr2:sPr1,s=r(),.=s,.&,mp -6 -1
  d vvvc:::a7:srelinv,.=r@:d{|@},.<>t,<<.<>2 -1
  d vvvv.i x y r P (P@torel(r))&((Pr2(P),Pr1(P))=(y,x))
  d vvvvc:::a7:storel,.=r@:d{@|},.<>t:.&1,<<.<>1 -1
  d vvvvc::sispair:.&2,<<.<>1,<d()pr -1 #1 #2
  d vvvvc:s()=:.&2,<<.<>1 -3
  d vvvvc:#::.&2:.&1,s=r(),.=t -2 -1 -1
  d vvvvc::#:a7,.=r@:.&1,<<.<>1 -1 -4
  d vvv<a1 -1 (y,x)@relinv(r)
  d vvv.i x y r (y,x)@relinv(r)
  d vvvc:::a7:srelinv,.=r@:d{|@},.<>t,<<.<>1 -1 P
  d vvvc.Emp -3 -1
  d vvvc.Ee -1
  d vvv.<> -12 -1
  d u<a4 -1 #x #x
  d vu<a4 -1 #y #y
  d vv<a4 -1 $r
  d v<a4 -1 $y
  d <a4 -1 $x
  m srelinv@
  ```
  </details>

<a id="sbiject"></a>
- 115. sbiject:biject(\$f,\$a,\$b)↔((funcon(\$f,\$a)∧(range(\$f)=\$b))∧oneval(relinv(\$f)))
  <details>
  <summary><b>证明过程</b></summary>

  ```
  d dvbiject
  d u<a4 -1 #b #b
  d vu<a4 -1 #a #a
  d vv<a4 -1 $f
  d v<a4 -1 $a
  d <a4 -1 $b
  m sbiject
  ```
  </details>

<a id="s&lt;&gt;rE!"></a>
- 116. s<>rE!:(∃!\$x:\$1)↔(∃!\$x:\$2)
  条件: (∀\$x:(\$1↔\$2))
  <details>
  <summary><b>证明过程</b></summary>

  ```
  hyp (V$x:($1<>$2))
  d dE! $x ##y $1
  d <a6 0 ##y
  d <a6 -1 $x
  d vv<a4 -1 ##y
  d v<a6 0 ##y
  d vv.<>r& -1 -2
  d vv.<>i $x ##y $x=##y
  d vv.<>r> -2 -1
  d .<>rE 0
  d v.<>rV -2
  d .<>rV -1
  d .<>r& -3 -1
  d .<>t -12 -1
  d dE! $x ##y $2
  d .<>s -1
  d .<>t -3 -1
  m s<>rE!
  ```
  </details>

<a id="sE!cn"></a>
- 117. sE!cn:(∃!\$z:#rp(#nf(\$1,\$z),\$x,\$z))
  条件: (∃!\$x:#nf(\$1,\$z))
  <details>
  <summary><b>证明过程</b></summary>

  ```
  hyp (E!$x:#nf($1,$z))
  d dE! $x ##y #nf(#nf(#nf($1,$z),$z),$z)
  d <<.<>1 -1 0
  d .&1 -1
  d .&2 -2
  d .Ecn -2 $z
  d dE! $z ##y #rp(#nf(#nf(#nf($1,$z),$z),$z),$x,$z)
  d <a6 -3 $z
  d v<a4 -1 $z
  d .& -4 -1
  d <<.<>2 -4 -1
  m sE!cn
  ```
  </details>

<a id="sE!cn&lt;&gt;"></a>
- 118. sE!cn<>:(∃!\$x:#nf(\$1,\$z))↔(∃!\$z:#rp(#nf(\$1,\$z),\$x,\$z))
  <details>
  <summary><b>证明过程</b></summary>

  ```
  d >sE!cn $x $1 $z
  d >sE!cn $z #rp(#nf($1,$z),$x,$z) $x
  d .<> -2 -1
  m sE!cn<>
  ```
  </details>

<a id="sEquiv"></a>
- 119. sEquiv:Equiv(#nf(\$a,\$r,\$x,\$y),#nf(\$b,\$r,\$x,\$y))↔(∃#nf(\$r,\$x,\$y):((∀#nf(\$x,\$y):((#nf(\$x,\$y)∈#nf(\$a,\$r,\$x,\$y))→(∃!#nf(\$y,\$x):((#nf(\$y,\$x)∈#nf(\$b,\$r,\$x,\$y))∧((#nf(\$x,\$y),#nf(\$y,\$x))∈#nf(\$r,\$x,\$y))))))∧(∀#nf(\$y,\$x):((#nf(\$y,\$x)∈#nf(\$b,\$r,\$x,\$y))→(∃!#nf(\$x,\$y):((#nf(\$x,\$y)∈#nf(\$a,\$r,\$x,\$y))∧((#nf(\$x,\$y),#nf(\$y,\$x))∈#nf(\$r,\$x,\$y))))))))
  <details>
  <summary><b>证明过程</b></summary>

  ```
  d dEquiv
  d vv.<>i a b Equiv(a,b)
  d vvvv.<>i a b r x x@a
  d vvvvv.<>i a b r x y y@b
  d vvvvvsRel a b r x y x r y
  d vvvvv.<>r& -2 -1
  d vvvvs<>rE! -1
  d vvvv.<>r> -5 -1
  d vvv.<>rV -1
  d vvvv.<>i a b r y y@b
  d vvvvv.<>i a b r y x x@a
  d vvvvvsRel a b r y x x r y
  d vvvvv.<>r& -2 -1
  d vvvvs<>rE! -1
  d vvvv.<>r> -5 -1
  d vvv.<>rV -1
  d vvv.<>r& -8 -1
  d vv.<>rE -1
  d vv.<>r<> -17 -1
  d v.<>rV -1
  d .<>rV -1
  d <<.<>1 -1 -21
  d u<a4 -1 #a #a
  d vu<a4 -1 #b #b
  d vv:#:.Ecn<>,.<>t -1 #r
  d vv:#::v:.Vcn<>:.Vcn<>,.<>r&,.<>rE,.<>t -1 #x #y
  d vv:#::v::v:.<>i:sE!cn<>,.<>r>,.<>rV::v:.<>i:sE!cn<>,.<>r>,.<>rV,.<>r&,.<>rE,.<>t -1 #y #x
  d vv:#::v::v:.<>i:sE!cn<>,.<>r>,.<>rV::v:.<>i:sE!cn<>,.<>r>,.<>rV,.<>r&,.<>rE,.<>t -1 $y $x
  d vv:#::v:.Vcn<>:.Vcn<>,.<>r&,.<>rE,.<>t -1 #nf($x,$y) #nf($y,$x)
  d vv:#:.Ecn<>,.<>t -1 #nf($r,$x,$y)
  d v<a4 -1 #nf($b,$r,$x,$y)
  d <a4 -1 #nf($a,$r,$x,$y)
  m sEquiv
  ```
  </details>

---

> 第 3/6 篇。正文中的 `$` 已转义为 `\$`, 不会触发公式渲染; 代码块内为原文。
> 命令可直接粘贴进游戏命令框；编号是相对编号，从空定理表开始逐行执行即可复现。


- [第一章 命题逻辑](https://hedgedoc.envs.net/IU_LnfotQT2iZjdZId9YFw)
- [第二章 一阶逻辑](https://hedgedoc.envs.net/L8W6ggVbSAOvS451Gs6PHw)
- [第三章 皮亚诺算术](https://hedgedoc.envs.net/oFtjqCXESCirxALGiuvRbw)
- [第四章 ZFC](https://hedgedoc.envs.net/ljOPRep8Qi6hXUek3BvMSg)
- [第五章 数系](https://hedgedoc.envs.net/zvcyamTRRwaRHnGHfEh2kQ)
- [第六章 类型论Σ依赖和前后](https://hedgedoc.envs.net/VlrYi5xMRxqt1FsZgqX_5A)
- [第七章 类型论W良基树前后](https://hedgedoc.envs.net/swx1zhnqS1ShQBuEbePFNQ)
- [第八章 同伦类型论(第1部分)](https://hedgedoc.envs.net/sCGKhuBrSzyRVRMCHG_X1g)
- [第八章 同伦类型论(第2部分)](https://hedgedoc.envs.net/H0kQsIfGQYSLwB-WUnLYxQ)
- [附录](https://hedgedoc.envs.net/h0sDOLJdRUy0TUkqEKNT3g)

# Deductrium 攻略 · 良序定理（第 4/6 篇）

> 承接第 3 篇；本篇：120. sbiject_Equiv ～ 132. sEquiv_biject。
> 第 1 篇有前言、符号定义与完整定理栈。

## 证明（续）

<a id="sbiject_Equiv"></a>
- 120. sbiject_Equiv:biject(\$r,\$a,\$b)→Equiv(\$a,\$b)
  <details>
  <summary><b>证明过程</b></summary>

  ```
  d vvvvdE! a b r x y y' (y@b)&((x,y)@r)
  d vvvv<a1 -1 x@a
  d vvv<a1 -1 biject(r,a,b)
  d vvvv.Erp a b r x (y@b)&((x,y)@r) y apply(r,x)
  d vvvv<a1 -1 x@a
  d vvv<a1 -1 biject(r,a,b)
  d vvv.i a b r biject(r,a,b)
  d vvvc<a6 -1 x
  d vvvcv:sbiject,<<.<>1 -1
  d vvvcv<a1 -1 x@a
  d vvvvv:::a7:storel,.=r@:d{@|},.<>t,<.<>2 a b r x P P r
  d vvvv<a4 -1 (x,apply(r,x))
  d vvvv<a1 -1 x@a
  d vvv<a1 -1 biject(r,a,b)
  d vvvcv:sfuncon::.&1,.&1,<<.<>1 -6
  d vvvcv<a1 -1 x@a
  d vvvv.i a b r x x@a
  d vvv<a1 -1 biject(r,a,b)
  d vvvcvc::a7:.&2,.=r@,<<.<>2 -3 -1
  d vvvcvc<sapply -1
  d vvvcvc:#::#:sispair_pair,.&,mp -7 -1
  d vvvcvc::sPr2:a7,.=r@:<storel_Pr2,<<.<>2 -1
  d vvvcvc::a7::.&1,.&2,.=r@,<<.<>1 -13 -1
  d vvvcvc:#:.&,mp -18 -1 -4
  d vvvcv::sisfunc:.&1,<<.<>1,.&2 -10
  d vvvcv:::soneval,<<.<>1,.Ve,vv.&m2 -1 x y' y
  d vvvcvvv::>>::.&1,.&2::.&2,.&2,.&:.i,cmp,.t -1 y@b y'@b
  d vvvcv<a1 -1 x@a
  d vvvcvc:#:.&,<<.<>2 -26 -5 -1
  d vvvvdE! a b r y x x' (x@a)&((x,y)@r)
  d vvvv<a1 -1 y@b
  d vvv<a1 -1 biject(r,a,b)
  d vvvc<a6 -26 y
  d vvvcv<a6 -1 x
  d vvvcvv:sbiject,<<.<>1 -1
  d vvvcvv:sfuncon::.&1,.&1,<<.<>1 -1
  d vvvcvv<a1 -1 (x,y)@torel(r)
  d vvvvv.i a b r y x (x,y)@torel(r)
  d vvvvvc::sPr1:a7,.=r@:<storel_Pr1,<<.<>2 -1
  d vvv<a1 -1 biject(r,a,b)
  d vvvcvvc::a7:.&2,.=r@,<<.<>1 -4 -1
  d vvvvvv:::a7:storel,.=r@:d{@|},.<>t,<.<>1 a b r y x P P r
  d vvvvv<a4 -1 (x,y)
  d vvvvv<a1 -1 (x,y)@torel(r)
  d vvvvvcmp -1 -7
  d vvv<a1 -1 biject(r,a,b)
  d vvvcvvc:#:.&1,.& -6 -1
  d vvvcv<a1 -1 y@b
  d vvvcv:sbiject,<<.<>1 -16
  d vvvcv<a1 -1 y@b
  d vvvv.i a b r y y@b
  d vvv<a1 -1 biject(r,a,b)
  d vvvcvc::a7::.&1,.&2,.=r@,<<.<>2 -3 -1
  d vvvcvc:srange<>,<<.<>1 -1 x
  d vvvcvc.Emp -7 -1
  d vvvcv:::soneval:.&2,<<.<>1,.Ve,vv.&m2 -7 y x' x
  d vvvcvvv:::srelinv@:srelinv@,.<>r&,<.<>1,.t -1
  d vvvcvvv::>>::.&1,.&2::.&2,.&2,.&:.i,cmp,.t -1 x@a x'@a
  d vvvcv<a1 -1 y@b
  d vvvcvc:#:.&,<<.<>2 -28 -5 -1
  d vvvc:sEquiv::.&,.Ei,<<.<>2 -32 -1
  d u<a4 -1 #a #a
  d vu<a4 -1 #b #b
  d vv<a4 -1 $r
  d v<a4 -1 $b
  d <a4 -1 $a
  m sbiject_Equiv
  ```
  </details>

<a id="sordEquiv"></a>
- 121. sordEquiv:(∃x:(ord(x)∧Equiv(x,A)))
  <details>
  <summary><b>证明过程</b></summary>

  ```
  d senum_stop
  d v.i x (ord(x)&(apply(enumeration(A,x),x)=A))&(Vy:((y@x)>~(apply(enumeration(A,y),y)=A)))
  d v::dvenum,.Ve,.Ve x
  d v<a1 -1 (ord(x)&(apply(enumeration(A,x),x)=A))&(Vy:((y@x)>~(apply(enumeration(A,y),y)=A)))
  d vc<a4 -1 enumeration(A,x)
  d vc:.&1,.&1 -4
  d vc<senumeration -1 A
  d vc<<.<>1 -3 -1
  d vc:sfuncon:.&1,<<.<>1 -1
  d vc::sisfunc:.&1,<<.<>1,<:>>:sisfunc::<sisrel_restr:<soneval_restr,.&,<<.<>2,.&m2 -1 x
  d vc:.&2:sdom_restr,<<a8 -2 enumeration(A,x) x 0
  d vc:#::sIs:sIS,.=t,.=t -1
  d vc:sfuncon:.&,<<.<>2 -3 -1
  d vvv::dvenum,.Ve,.Ve x z P
  d v<a1 -1 (ord(x)&(apply(enumeration(A,x),x)=A))&(Vy:((y@x)>~(apply(enumeration(A,y),y)=A)))
  d vcvv<a4 -1 enumeration(A,x)
  d vc<a6 -15 z
  d vcv<a6 -1 P
  d vcvv:.&1,.&1 -1
  d vcvv<senumeration -1 A
  d vcvv<<.<>1 -5 -1
  d vcvv::sfuncon:.&1,<<.<>1,.&1 -1
  d vcvv<a1 -1 (P,z)@torel(restr(enumeration(A,x),x))
  d vvv:v::::a7:storel,.=r@:d{@|},.<>t,<.<>1,c.&1,<a4 x z P # # (P,z) enumeration(A,x)
  d v<a1 -1 (ord(x)&(apply(enumeration(A,x),x)=A))&(Vy:((y@x)>~(apply(enumeration(A,y),y)=A)))
  d vcvv<a1 -1 (P,z)@torel(restr(enumeration(A,x),x))
  d vvv:v:::a7:srestr,.=r@:d{@|},.<>t,<.<>1,<a4 x z P # # (P,z) enumeration(A,x) x
  d v<a1 -1 (ord(x)&(apply(enumeration(A,x),x)=A))&(Vy:((y@x)>~(apply(enumeration(A,y),y)=A)))
  d vcvv<a1 -1 (P,z)@torel(restr(enumeration(A,x),x))
  d vvv:v::::a7:storel,.=r@:d{@|},.<>t,<.<>1,c.&1,<a4 x z P # # (P,z) restr(enumeration(A,x),x)
  d v<a1 -1 (ord(x)&(apply(enumeration(A,x),x)=A))&(Vy:((y@x)>~(apply(enumeration(A,y),y)=A)))
  d vcvv<a1 -1 (P,z)@torel(restr(enumeration(A,x),x))
  d vvv.i x z P (P,z)@torel(restr(enumeration(A,x),x))
  d v<a1 -1 (ord(x)&(apply(enumeration(A,x),x)=A))&(Vy:((y@x)>~(apply(enumeration(A,y),y)=A)))
  d vcvvcmp -3 -1
  d vcvvcmp -7 -1
  d vcvvc:#:.&1,mp -11 -1
  d vcvvc<<sapply_pair@ -15 -1
  d vvv:v:::a7:d\,.=r@:d{@|},.<>t,<.<>1,<a4 x z P # # apply(enumeration(A,x),P) A image(enumeration(A,x),P)
  d v<a1 -1 (ord(x)&(apply(enumeration(A,x),x)=A))&(Vy:((y@x)>~(apply(enumeration(A,y),y)=A)))
  d vcvv<a1 -1 (P,z)@torel(restr(enumeration(A,x),x))
  d vcvv:.&2,<a4 -21 P
  d vcvv<a1 -1 (P,z)@torel(restr(enumeration(A,x),x))
  d vcvvc::sPr1:a7,.=r@:.&2,<<.<>2 -8
  d vcvvc<::d<:s<S,<<.<>1,<a4 -1 #
  d vcvvcmp -3 -1
  d vvvvvvv>senum_apply= x z P f g x y
  d v<a1 -1 (ord(x)&(apply(enumeration(A,x),x)=A))&(Vy:((y@x)>~(apply(enumeration(A,y),y)=A)))
  d vcvv:v:v:v<a4,<a4,<a4,<a4 -1 P x enumeration(A,P) enumeration(A,x)
  d vcvv<a1 -1 (P,z)@torel(restr(enumeration(A,x),x))
  d vcvv<a1 -32 (P,z)@torel(restr(enumeration(A,x),x))
  d vcvv<a1 -32 (P,z)@torel(restr(enumeration(A,x),x))
  d vcvvc<<sord@ord -2 -9
  d vcvvc<senumeration -1 A
  d vcvvc:#:::.&,.&,.&,mp -5 -4 -11 -3 -1
  d vcvvc<a4 -1 P
  d vvv::a7:dS,.=r@::dU:::d{.}:a7,<<.<>2,.|2,<<.<>2,<<.<>2 x z P P
  d v<a1 -1 (ord(x)&(apply(enumeration(A,x),x)=A))&(Vy:((y@x)>~(apply(enumeration(A,y),y)=A)))
  d vcvv<a1 -1 (P,z)@torel(restr(enumeration(A,x),x))
  d vcvvcmp -4 -1
  d vcvv:.&2,<a4 -43 P
  d vcvv<a1 -1 (P,z)@torel(restr(enumeration(A,x),x))
  d vcvvcmp -1 -19
  d vcvvc:.=s,<<a8 -4 -1 0
  d vcvvc:.&1,<<.a30 -19 -1
  d vcvvc:.&2,mp -20 -1
  d vcvvc<:schoice,.&2 -2
  d vcvvc:.=s,<<a8 -2 -1 0
  d vcvvcmp -28 -1
  d vcvvc:#:.&1,<<a8 -32 -1 0
  d vcv<a1 -1 z@range(restr(enumeration(A,x),x))
  d vv.i x z z@range(restr(enumeration(A,x),x))
  d v<a1 -1 (ord(x)&(apply(enumeration(A,x),x)=A))&(Vy:((y@x)>~(apply(enumeration(A,y),y)=A)))
  d vcvc:srange<>,<<.<>1 -1 P
  d vcvc:.Emp,.Ee -4 -1
  d vc:.&1,.&2 -74
  d vc<a1 -1 ~((A\image(enumeration(A,x),x))={})
  d v:v:::a7:d\,.=r@:d{@|},.<>t,<.<>1,<a4 x # # apply(enumeration(A,x),x) A image(enumeration(A,x),x)
  d v<a1 -1 (ord(x)&(apply(enumeration(A,x),x)=A))&(Vy:((y@x)>~(apply(enumeration(A,y),y)=A)))
  d vc<a1 -1 ~((A\image(enumeration(A,x),x))={})
  d v::dvenum,.Ve,.Ve x
  d v<a1 -1 (ord(x)&(apply(enumeration(A,x),x)=A))&(Vy:((y@x)>~(apply(enumeration(A,y),y)=A)))
  d vc<a4 -1 enumeration(A,x)
  d vc:.&1,.&1 -82
  d vc<senumeration -1 A
  d vc<<.<>1 -3 -1
  d vc:.&2,<a4 -1 x
  d v::a7:dS,.=r@::dU:::d{.}:a7,<<.<>2,.|2,<<.<>2,<<.<>2 x x
  d v<a1 -1 (ord(x)&(apply(enumeration(A,x),x)=A))&(Vy:((y@x)>~(apply(enumeration(A,y),y)=A)))
  d vcmp -3 -1
  d vc<a1 -1 ~((A\image(enumeration(A,x),x))={})
  d v.i x ~((A\image(enumeration(A,x),x))={})
  d v<a1 -1 (ord(x)&(apply(enumeration(A,x),x)=A))&(Vy:((y@x)>~(apply(enumeration(A,y),y)=A)))
  d vcc:.&2,mp -3 -1
  d vcc<:schoice,.&2 -2
  d vcc:.=s,<<a8 -2 -1 0
  d vccmp -17 -1
  d vcc:#:.&1,<<a8 -21 -1 0
  d vcc:#:sn@self,.m -1 ~~((A\image(enumeration(A,x),x))={})
  d vc:<a3,<.mn -1
  d vcu:a7,.=r@ -1 # #
  d vcv::::a7:d\,.=r@:d{@|},.<>t,.<>s,.<>t -1
  d vcv:<.<>1,<.a30 -1
  d vcv:#::d{},<a4,mp -1
  d vcv::d&,.<>rn,<<.<>1 -1
  d vcv<.ne -1
  d vcvc<.ne -1
  d vc:simage,<<a8 -1 enumeration(A,x) x 0
  d vcu<a4 -1 z z
  d vc:v.<>,<sext -35 -1
  d vc::<a6,<a6,<a6 -109 y z₁ z₂
  d vcvvv:.&1,.&1 -1
  d vcvvv<a1 -1 (y,z₁)@relinv(restr(enumeration(A,x),x))
  d vvvvv:::a7:srestr,.=r@:d{@|},.<>t,<.<>1 x y z₁ z₂ # # enumeration(A,x) x
  d v<a1 -1 (ord(x)&(apply(enumeration(A,x),x)=A))&(Vy:((y@x)>~(apply(enumeration(A,y),y)=A)))
  d vcvvv<a4 -1 (z₁,y)
  d vcvvv<a1 -1 (y,z₁)@relinv(restr(enumeration(A,x),x))
  d vvvv.i x y z₁ z₂ (y,z₁)@relinv(restr(enumeration(A,x),x))
  d v<a1 -1 (ord(x)&(apply(enumeration(A,x),x)=A))&(Vy:((y@x)>~(apply(enumeration(A,y),y)=A)))
  d vcvvvc:srelinv@,<<.<>2 -1
  d vcvvvcmp -4 -1
  d vcvvvc::sPr1:a7,.=r@:.&2,<<.<>2 -1
  d vcvvvc<<sord@ord -10 -1
  d vcvvvc<a1 -1 (y,z₂)@relinv(restr(enumeration(A,x),x))
  d vcvvv<a1 -13 (y,z₂)@relinv(restr(enumeration(A,x),x))
  d vcvvv<a4 -11 (z₂,y)
  d vcvvv<a1 -1 (y,z₂)@relinv(restr(enumeration(A,x),x))
  d vvvv.i x y z₁ z₂ (y,z₂)@relinv(restr(enumeration(A,x),x))
  d v<a1 -1 (ord(x)&(apply(enumeration(A,x),x)=A))&(Vy:((y@x)>~(apply(enumeration(A,y),y)=A)))
  d vcvvvc:srelinv@,<<.<>2 -1
  d vcvvvcmp -4 -1
  d vcvvvc::sPr1:a7,.=r@:.&2,<<.<>2 -1
  d vcvvvc<<sord@ord -8 -1
  d vcvvv<a1 -1 (y,z₁)@relinv(restr(enumeration(A,x),x))
  d vcvvvcc<<sordtri -11 -1
  d vcvvvcc<:>:.|1,.|2:>.|1:>:.|2,.|2,:.|m,.|m -1
  d vcvvvcc<a1 -1 ~(z₁=z₂)
  d vvvv.i x y z₁ z₂ ~(z₁=z₂)
  d v<a1 -1 (ord(x)&(apply(enumeration(A,x),x)=A))&(Vy:((y@x)>~(apply(enumeration(A,y),y)=A)))
  d vcvvv<a1 -1 (y,z₂)@relinv(restr(enumeration(A,x),x))
  d vcvvv<a1 -1 (y,z₁)@relinv(restr(enumeration(A,x),x))
  d vcvvvccc<:d|,<<.<>1 -5 -1
  d vvvvvv::dvenum,.Ve,.Ve x y z₁ z₂ z₁ z₂
  d v<a1 -1 (ord(x)&(apply(enumeration(A,x),x)=A))&(Vy:((y@x)>~(apply(enumeration(A,y),y)=A)))
  d vcvvvvv<a4 -1 enumeration(A,x)
  d vcvvv:<a6,<a6 -35 z₁ z₂
  d vcvvvvv:.&1,.&1 -1
  d vcvvvvv<senumeration -1 A
  d vcvvvvv<<.<>1 -4 -1
  d vcvvvvv::sfuncon:.&1,<<.<>1,.&1 -1
  d vcvvvvv<a1 -1 (y,z₁)@relinv(restr(enumeration(A,x),x))
  d vvvvvvv:::a7:storel,.=r@:d{@|},.<>t,<.<>1 x y z₁ z₂ z₁ z₂ # # enumeration(A,x)
  d v<a1 -1 (ord(x)&(apply(enumeration(A,x),x)=A))&(Vy:((y@x)>~(apply(enumeration(A,y),y)=A)))
  d vcvvvvv<a4 -1 (z₁,y)
  d vcvvvvv<a1 -1 (y,z₁)@relinv(restr(enumeration(A,x),x))
  d vvvvvvv:::a7:srestr,.=r@:d{@|},.<>t,<.<>1 x y z₁ z₂ z₁ z₂ # # enumeration(A,x) x
  d v<a1 -1 (ord(x)&(apply(enumeration(A,x),x)=A))&(Vy:((y@x)>~(apply(enumeration(A,y),y)=A)))
  d vcvvvvv<a4 -1 (z₁,y)
  d vcvvvvv<a1 -1 (y,z₁)@relinv(restr(enumeration(A,x),x))
  d vvvvvv.i x y z₁ z₂ z₁ z₂ (y,z₁)@relinv(restr(enumeration(A,x),x))
  d v<a1 -1 (ord(x)&(apply(enumeration(A,x),x)=A))&(Vy:((y@x)>~(apply(enumeration(A,y),y)=A)))
  d vcvvvvvc:srelinv@,<<.<>2 -1
  d vcvvvvvcmp -4 -1
  d vcvvvvvc:#:.&1,mp -9 -1
  d vcvvvvvc:#:.&1,<<sapply_pair@ -14 -1
  d vcvvvvvc<a1 -1 (y,z₂)@relinv(restr(enumeration(A,x),x))
  d vcvvvvv<a1 -17 (y,z₂)@relinv(restr(enumeration(A,x),x))
  d vcvvvvv<a4 -15 (z₂,y)
  d vcvvvvv<a1 -1 (y,z₂)@relinv(restr(enumeration(A,x),x))
  d vcvvvvv<a4 -13 (z₂,y)
  d vcvvvvv<a1 -1 (y,z₂)@relinv(restr(enumeration(A,x),x))
  d vvvvvv.i x y z₁ z₂ z₁ z₂ (y,z₂)@relinv(restr(enumeration(A,x),x))
  d v<a1 -1 (ord(x)&(apply(enumeration(A,x),x)=A))&(Vy:((y@x)>~(apply(enumeration(A,y),y)=A)))
  d vcvvvvvc:srelinv@,<<.<>2 -1
  d vcvvvvvcmp -4 -1
  d vcvvvvvc:#:.&1,mp -7 -1
  d vcvvvvvc:#:.&1,<<sapply_pair@ -10 -1
  d vcvvvvv<a1 -1 (y,z₁)@relinv(restr(enumeration(A,x),x))
  d vcvvvvvcc:#:.=s,.=t -13 -1
  d vvvvvvv:::a7:storel,.=r@:d{@|},.<>t,<.<>2 x y z₁ z₂ z₁ z₂ # # enumeration(A,x)
  d v<a1 -1 (ord(x)&(apply(enumeration(A,x),x)=A))&(Vy:((y@x)>~(apply(enumeration(A,y),y)=A)))
  d vcvvvvv<a4 -1 (z₁,apply(enumeration(A,x),z₁))
  d vcvvvvv<a1 -1 (y,z₁)@relinv(restr(enumeration(A,x),x))
  d vcvvvvv::sfuncon:.&1,<<.<>1,.&2 -35
  d vcvvvvv<a1 -1 (y,z₁)@relinv(restr(enumeration(A,x),x))
  d vcvvvvvc::sPr1:a7,.=r@:.&2,<<.<>2 -23
  d vcvvvvvc<::d<:s<S,<<.<>1,<a4 -1 #
  d vcvvvvvc:.=s,<<a8 -3 -1 0
  d vcvvvvvc<sapply -1
  d vcvvvvvc:#::#:sispair_pair,.&,mp -7 -1
  d vvvvvv::sPr1:a7,.=r@,<.<>1 x y z₁ z₂ z₁ z₂ z₁ z₂ apply(enumeration(A,x),z₁)
  d v<a1 -1 (ord(x)&(apply(enumeration(A,x),x)=A))&(Vy:((y@x)>~(apply(enumeration(A,y),y)=A)))
  d vcvvvvv<a1 -1 (y,z₁)@relinv(restr(enumeration(A,x),x))
  d vvvvvv:v:::a7:srestr,.=r@:d{@|},.<>t,<.<>2,<a4 x y z₁ z₂ z₁ z₂ # # (z₁,apply(enumeration(A,x),z₁)) enumeration(A,x) z₂
  d v<a1 -1 (ord(x)&(apply(enumeration(A,x),x)=A))&(Vy:((y@x)>~(apply(enumeration(A,y),y)=A)))
  d vcvvvvv<a1 -1 (y,z₁)@relinv(restr(enumeration(A,x),x))
  d vcvvvvvc::<a1,c.&,.t -7 -4 -1
  d vvvvvvv:::a7:storel,.=r@:d{@|},.<>t,<.<>2 x y z₁ z₂ z₁ z₂ # # restr(enumeration(A,x),z₂)
  d v<a1 -1 (ord(x)&(apply(enumeration(A,x),x)=A))&(Vy:((y@x)>~(apply(enumeration(A,y),y)=A)))
  d vcvvvvv<a4 -1 (z₁,apply(enumeration(A,x),z₁))
  d vcvvvvv:>:#:sispair_pair,.&,.t -1
  d vcvvvvv<a1 -1 (y,z₁)@relinv(restr(enumeration(A,x),x))
  d vcvvvvvc.t -6 -1
  d vcvvvvvcc::sPr2:a7,.=r@:<storel_Pr2,<<.<>2 -1
  d vcvvvvvc::simage,.=s,<<a8 -1 enumeration(A,x) z₂ 0
  d vcvvvvvcc<:a8,.cs -1 apply(enumeration(A,x),z₁) apply(enumeration(A,x),z₂) 0
  d vcvvvvvc<a1 -1 (y,z₂)@relinv(restr(enumeration(A,x),x))
  d vvvvvv:v:::a7:d\,.=r@:d{@|},.<>t,<.<>1,<a4 x y z₁ z₂ z₁ z₂ # # apply(enumeration(A,x),z₂) A image(enumeration(A,x),z₂)
  d v<a1 -1 (ord(x)&(apply(enumeration(A,x),x)=A))&(Vy:((y@x)>~(apply(enumeration(A,y),y)=A)))
  d vcvvvvv<a1 -1 (y,z₂)@relinv(restr(enumeration(A,x),x))
  d vcvvvvv:.&2,<a4 -62 z₂
  d vcvvvvv<a1 -1 (y,z₂)@relinv(restr(enumeration(A,x),x))
  d vcvvvvvc::sPr1:a7,.=r@:.&2,<<.<>2 -38
  d vcvvvvvc<::d<:s<S,<<.<>1,<a4 -1 #
  d vcvvvvvcmp -3 -1
  d vvvvvvvvvv>senum_apply= x y z₁ z₂ z₁ z₂ f g x y
  d v<a1 -1 (ord(x)&(apply(enumeration(A,x),x)=A))&(Vy:((y@x)>~(apply(enumeration(A,y),y)=A)))
  d vcvvvvv:v:v:v<a4,<a4,<a4,<a4 -1 z₂ x enumeration(A,z₂) enumeration(A,x)
  d vcvvvvv<a1 -1 (y,z₂)@relinv(restr(enumeration(A,x),x))
  d vcvvvvv<a1 -73 (y,z₂)@relinv(restr(enumeration(A,x),x))
  d vcvvvvv<a1 -73 (y,z₂)@relinv(restr(enumeration(A,x),x))
  d vcvvvvvc<<sord@ord -2 -9
  d vcvvvvvc<senumeration -1 A
  d vcvvvvvc:#:::.&,.&,.&,mp -5 -4 -11 -3 -1
  d vcvvvvvc<a4 -1 z₂
  d vvvvvv::a7:dS,.=r@::dU:::d{.}:a7,<<.<>2,.|2,<<.<>2,<<.<>2 x y z₁ z₂ z₁ z₂ z₂
  d v<a1 -1 (ord(x)&(apply(enumeration(A,x),x)=A))&(Vy:((y@x)>~(apply(enumeration(A,y),y)=A)))
  d vcvvvvv<a1 -1 (y,z₂)@relinv(restr(enumeration(A,x),x))
  d vcvvvvvcmp -4 -1
  d vcvvvvv:.&2,<a4 -84 z₂
  d vcvvvvv<a1 -1 (y,z₂)@relinv(restr(enumeration(A,x),x))
  d vcvvvvvcmp -1 -19
  d vcvvvvvc:.=s,<<a8 -4 -1 0
  d vcvvvvvc:.&1,<<.a30 -19 -1
  d vcvvvvvc:.&2,mp -20 -1
  d vcvvvvvc<:schoice,.&2 -2
  d vcvvvvvc:.=s,<<a8 -2 -1 0
  d vcvvvvvcmp -28 -1
  d vcvvvvvc.&2 -1
  d vcvvvvv<a1 -1 (y,z₁)@relinv(restr(enumeration(A,x),x))
  d vcvvvvvcc:#::<a1,<a1,c::c.m,<.a30,<.mn -34 -1
  d vcvvvvvcc:::<a1,c.m,<.a30,<.mn -63 -1
  d vcvvvvvcc<a1 -1 ~(z₁=z₂)
  d vcvvv:.Ve,.Ve -1
  d vcvvv<a1 -1 ~(z₁=z₂)
  d vcvvv<a1 -1 (y,z₂)@relinv(restr(enumeration(A,x),x))
  d vcvvv<a1 -1 (y,z₁)@relinv(restr(enumeration(A,x),x))
  d vcvvvc<a1 -129 ~(z₁=z₂)
  d vcvvvc<a1 -1 (y,z₂)@relinv(restr(enumeration(A,x),x))
  d vcvvvc<a1 -121 ~(z₁=z₂)
  d vcvvv<a1 -1 (y,z₁)@relinv(restr(enumeration(A,x),x))
  d vcvvvccc::mp,mp,mp -5 -3 -1 -111
  d vcvvvu<a4 -10 # #
  d vcvvv:v<a4,<a4 -1 z₁ z₂
  d vcvvv<a1 -1 ~(z₁=z₂)
  d vcvvv<a1 -1 (y,z₂)@relinv(restr(enumeration(A,x),x))
  d vcvvv<a1 -1 (y,z₁)@relinv(restr(enumeration(A,x),x))
  d vcvvvc:>.=s,<<.a30 -119
  d vcvvv<a1 -1 (y,z₂)@relinv(restr(enumeration(A,x),x))
  d vcvvv<a1 -1 (y,z₁)@relinv(restr(enumeration(A,x),x))
  d vcvvvccc::mp,mp,mp -4 -10 -12 -1
  d vcvvvccc.|n -10 -1
  d vcvvvccc.m -121 -1 z₁=z₂
  d vcvvvcc<.mn -1
  d vc:soneval,<<.<>2 -1
  d vc:sbiject::.&,.&,<<.<>2 -253 -156 -1
  d vc<sbiject_Equiv -1
  d vc::.&1,.&1,.& -266 -1
  d .Emp -1 -268
  m sordEquiv
  ```
  </details>

<a id="sXi"></a>
- 122. sXi:(\$x,\$y)∈(\$aX\$b)
  条件: \$x∈\$a , \$y∈\$b
  <details>
  <summary><b>证明过程</b></summary>

  ```
  hyp $x@$a
  hyp $y@$b
  d dX $a #m #n $b
  d dUnion ($x,$y) # {{(#m,#n)|#n@$b}|#m@$a}
  d d{|@} ($x,$y) #n $b ($x,#n)
  d a7 ($x,$y)
  d .& 1 -1
  d a4 #n ~((#n@$b)&(($x,#n)=($x,$y))) $y
  d <.a32 -1
  d mp -1 -3
  d <:dE,<.<>2 -1
  d <<.<>2 -7 -1
  d d{|@} {($x,#n)|#n@$b} #m $a {(#m,#n)|#n@$b}
  d a4 #m ~((#m@$a)&({(#m,#n)|#n@$b}={($x,#n)|#n@$b})) $x
  d <.a32 -1
  d c<:dE,<.<>2 -1
  d a7 {($x,#n)|#n@$b}
  d .& 0 -1
  d mp -3 -1
  d <<.<>2 -7 -1
  d a4 # ~((#@{{(#m,#n)|#n@$b}|#m@$a})&(($x,$y)@#)) {($x,#n)|#n@$b}
  d <.a32 -1
  d c<:dE,<.<>2 -1
  d .& -4 -12
  d mp -2 -1
  d <<.<>2 -22 -1
  d .=s -24
  d <<a8 -1 -2 -1
  m sXi
  ```
  </details>

<a id="s&lt;t"></a>
- 123. s<t:\$0<\$2
  条件: \$0<\$1 , \$1<\$2
  <details>
  <summary><b>证明过程</b></summary>

  ```
  hyp $0<$1
  hyp $1<$2
  d d< $0 ##x $1
  d d< $1 ##x $2
  d <<.<>1 -2 0
  d <<.<>1 -2 1
  d v.t -2 -1
  d d< $0 ##x $2
  d <<.<>2 -1 -2
  m s<t
  ```
  </details>

<a id="sOrder"></a>
- 124. sOrder:Order(#nf(\$x,\$a,\$b,\$c),#nf(\$r,\$a,\$b,\$c))↔((∀#nf(\$a,\$b,\$c):(∀#nf(\$b,\$c):(((#nf(\$a,\$b,\$c)∈#nf(\$x,\$a,\$b,\$c))∧(#nf(\$b,\$c)∈#nf(\$x,\$a,\$b,\$c)))→((((#nf(\$a,\$b,\$c),#nf(\$b,\$c))∈#nf(\$r,\$a,\$b,\$c))|((#nf(\$b,\$c),#nf(\$a,\$b,\$c))∈#nf(\$r,\$a,\$b,\$c)))∧((((#nf(\$a,\$b,\$c),#nf(\$b,\$c))∈#nf(\$r,\$a,\$b,\$c))∧((#nf(\$b,\$c),#nf(\$a,\$b,\$c))∈#nf(\$r,\$a,\$b,\$c)))→(#nf(\$a,\$b,\$c)=#nf(\$b,\$c)))))))∧(∀#nf(\$a,\$b,\$c):(∀#nf(\$b,\$c):(∀\$c:((((#nf(\$a,\$b,\$c)∈#nf(\$x,\$a,\$b,\$c))∧(#nf(\$b,\$c)∈#nf(\$x,\$a,\$b,\$c)))∧(\$c∈#nf(\$x,\$a,\$b,\$c)))→((((#nf(\$a,\$b,\$c),#nf(\$b,\$c))∈#nf(\$r,\$a,\$b,\$c))∧((#nf(\$b,\$c),\$c)∈#nf(\$r,\$a,\$b,\$c)))→((#nf(\$a,\$b,\$c),\$c)∈#nf(\$r,\$a,\$b,\$c))))))))
  <details>
  <summary><b>证明过程</b></summary>

  ```
  d dOrder
  d vvvv.<>i x r a b (a@x)&(b@x)
  d vvvvsRel x r a b a r b
  d vvvvsRel x r a b b r a
  d vvvv.<>r| -2 -1
  d vvvvsRel x r a b a r b
  d vvvvsRel x r a b b r a
  d vvvv.<>r& -2 -1
  d vvvv.<>i x r a b a=b
  d vvvv.<>r<> -2 -1
  d vvvv.<>r& -6 -1
  d vvvv.<>r> -10 -1
  d vvv.<>rV -1
  d vv.<>rV -1
  d vvvvv.<>i x r a b c ((a@x)&(b@x))&(c@x)
  d vvvvvsRel x r a b c a r b
  d vvvvvsRel x r a b c b r c
  d vvvvv.<>r& -2 -1
  d vvvvvsRel x r a b c a r c
  d vvvvv.<>r> -2 -1
  d vvvvv.<>r> -6 -1
  d vvvv.<>rV -1
  d vvv.<>rV -1
  d vv.<>rV -1
  d vv.<>r& -11 -1
  d vv.<>t -25 -1
  d vvvv.<>i x r a b (a@x)&(b@x)
  d vvvv.i x r a b (((a,b)@r)|((b,a)@r))&((((a,b)@r)&((b,a)@r))>(a=b))
  d vvvvc:.&1,<:a8,.cs -1 a b 0
  d vvvvcc.|i -1
  d vvvvc:>:.=s,<a8,cmp -1 1
  d vvvvc:>:.=s,<a8,cmp -2 -1
  d vvvvcc.& -2 -1
  d vvvvc:.&2,.<> -6 -1
  d vvvvc:.&1,.& -7 -1
  d vvvv::>>:.&1::.&2,<.<>1,.&:.i,cmp,.<> -1
  d vvvv.<>r> -10 -1
  d vvv.<>rV -1
  d vv.<>rV -1
  d vv.<>i x r (Va:(Vb:(Vc:((((a@x)&(b@x))&(c@x))>((((a,b)@r)&((b,c)@r))>((a,c)@r))))))
  d vv.<>r& -2 -1
  d vv.<>t -16 -1
  d u<a4 -1 #x #x
  d vu<a4 -1 #r #r
  d vv:#::.Vcn<>:.Vcn<>,.<>r&,.<>t -1 #a #a
  d vv:#:::v.Vcn<>,.<>rV::v.Vcn<>,.<>rV,.<>r&,.<>t -1 #b #b
  d vv:#::.<>i::v:v.Vcn<>,.<>rV,.<>rV,.<>r&,.<>t -1 #c
  d vv:#::.<>i::v:v.Vcn<>,.<>rV,.<>rV,.<>r&,.<>t -1 $c
  d vv:#:::v.Vcn<>,.<>rV::v.Vcn<>,.<>rV,.<>r&,.<>t -1 $b #nf($b,$c)
  d vv:#::.Vcn<>:.Vcn<>,.<>r&,.<>t -1 #nf($a,$b) #nf($a,$b,$c)
  d v<a4 -1 #nf($r,$a,$b,$c)
  d <a4 -1 #nf($x,$a,$b,$c)
  m sOrder
  ```
  </details>

<a id="sWellOrder"></a>
- 125. sWellOrder:WellOrder(#nf(\$x,m,n,s),#nf(\$r,m,n,s))↔(Order(#nf(\$x,m,n,s),#nf(\$r,m,n,s))∧(∀s:(((s<#nf(\$x,m,n,s))∧¬(s={}))→(∃m:((m∈s)∧(∀n:((n∈s)→((m,n)∈#nf(\$r,m,n,s)))))))))
  <details>
  <summary><b>证明过程</b></summary>

  ```
  d dWOrder
  d vv:#::.<>i::v:.<>i::v:.<>i::v:.<>i:sRel,.<>r>,.<>rV,.<>r&,.<>rE,.<>r>,.<>rV,.<>r&,.<>t -1
  d u<a4 -1 # #
  d v<a4 -1 #nf($r,s,m,n)
  d <a4 -1 #nf($x,m,n,s)
  m sWellOrder
  ```
  </details>

<a id="s{@|}cn"></a>
- 126. s{@|}cn:{#nf(\$x,\$z)∈#nf(\$y,\$x,\$z)|#nf(\$0,\$z)}={#nf(\$z,\$x)∈#nf(\$y,\$x,\$z)|#rp(#nf(\$0,\$z),#nf(\$x,\$z),#nf(\$z,\$x))}
  <details>
  <summary><b>证明过程</b></summary>

  ```
  d vd{@|} #nf($x,$z) #nf($x,$z) #nf($y,$x,$z) #nf($0,$z)
  d vd{@|} #nf($z,$x) #nf($z,$x) #nf($y,$x,$z) #rp(#nf($0,$z),#nf($x,$z),#nf($z,$x))
  d .Vcn -1 #nf($x,$z)
  d v.<>s -1
  d v.<>t -4 -1
  d <sext -1
  m s{@|}cn
  ```
  </details>

<a id="sord_Well"></a>
- 127. sord_Well:ord(\$α)→WellOrder(\$α,{\$ρ∈\$αX\$α|(Pr1(\$ρ)<Pr2(\$ρ))})
  <details>
  <summary><b>证明过程</b></summary>

  ```
  d vvv.i α a b (a@α)&(b@α)
  d vvvc:.&1:.&2,sXi -1 -1
  d v<a1 -1 ord(α)
  d v.i α ord(α)
  d vc:<a6,<a6 -1 a b
  d vcvv<a1 -1 (a@α)&(b@α)
  d v<a1 -6 ord(α)
  d vcvvc:#:.&1,<<sord@ord -2 -1
  d vcvvc:#:.&2,<<sord@ord -3 -2
  d vcvvc>:<<sord<@|=:.|1,<<.<>2 -2 -1
  d vcvvcc::sPr1:sPr2,s=r<,<<.<>1 -1 b a
  d vvvv:d{@|},<.<>2 α a b ρ ρ αXα Pr1(ρ)<Pr2(ρ)
  d vvv<a4 -1 (a,b)
  d vvv<a1 -1 (a@α)&(b@α)
  d v<a1 -1 ord(α)
  d vcvvc:::<a1,c.&,.t,c.|1 -13 -5 -1 (b,a)@{ρ@αXα|(Pr1(ρ)<Pr2(ρ))}
  d vvvc:.&2:.&1,sXi -16 -16
  d v<a1 -1 ord(α)
  d vcvvc>:<<sord<@|=:.|1,<<.<>2 -10 -11
  d vcvvcc::sPr1:sPr2,s=r<,<<.<>1 -1 a b
  d vvv<a4 -9 (b,a)
  d vvv<a1 -1 (a@α)&(b@α)
  d v<a1 -1 ord(α)
  d vcvvc:::<a1,c.&,.t,c.|2 -6 -4 -1 (a,b)@{ρ@αXα|(Pr1(ρ)<Pr2(ρ))}
  d vvv:s<i,<:a8,.cs α a b a b a -1
  d vvvc::sPr1:sPr2,s=r<,<<.<>1 -1 b a
  d vvv<a1 -1 (a@α)&(b@α)
  d vvvc:::<a1,c.&,.t,c.|1 -26 -1 -14 (b,a)@{ρ@αXα|(Pr1(ρ)<Pr2(ρ))}
  d v<a1 -1 ord(α)
  d vcvvc<::::sord,<<.<>1,.&2,.Ve,.Ve -24 -23
  d vcvvc<:.|m,.|m -15 -7 -2 -1
  d vvvv:d{@|},<.<>1 α a b ρ ρ αXα Pr1(ρ)<Pr2(ρ)
  d vvv<a4 -1 (a,b)
  d vvv<a1 -1 ((a,b)@{ρ@αXα|(Pr1(ρ)<Pr2(ρ))})&((b,a)@{ρ@αXα|(Pr1(ρ)<Pr2(ρ))})
  d vvv.i α a b ((a,b)@{ρ@αXα|(Pr1(ρ)<Pr2(ρ))})&((b,a)@{ρ@αXα|(Pr1(ρ)<Pr2(ρ))})
  d vvvc:#:.&1,mp -2 -1
  d vvvc::sPr1:sPr2,s=r<:.&2,<<.<>2 -1
  d vvv<a4 -6 (b,a)
  d vvv<a1 -1 ((a,b)@{ρ@αXα|(Pr1(ρ)<Pr2(ρ))})&((b,a)@{ρ@αXα|(Pr1(ρ)<Pr2(ρ))})
  d vvvc:#:.&2,mp -1 -5
  d vvvc::sPr1:sPr2,s=r<:.&2,<<.<>2 -1
  d vvvc:.&,<s=< -5 -1
  d vvv<a1 -1 (a@α)&(b@α)
  d v<a1 -1 ord(α)
  d vcvvc.& -14 -1
  d vvvvvd{@|} α a b c ρ ρ αXα Pr1(ρ)<Pr2(ρ)
  d vvvv<a4 -1 (a,c)
  d vvvv<a1 -1 ((a,b)@{ρ@αXα|(Pr1(ρ)<Pr2(ρ))})&((b,c)@{ρ@αXα|(Pr1(ρ)<Pr2(ρ))})
  d vvvv<a1 -1 ((a@α)&(b@α))&(c@α)
  d vvvv.i α a b c ((a@α)&(b@α))&(c@α)
  d vvvvc::.&1,.&1:.&2,sXi -1 -1
  d vvvvc<a1 -1 ((a,b)@{ρ@αXα|(Pr1(ρ)<Pr2(ρ))})&((b,c)@{ρ@αXα|(Pr1(ρ)<Pr2(ρ))})
  d vvvv<a4 -7 (a,b)
  d vvvv<a1 -1 ((a,b)@{ρ@αXα|(Pr1(ρ)<Pr2(ρ))})&((b,c)@{ρ@αXα|(Pr1(ρ)<Pr2(ρ))})
  d vvvv.i α a b c ((a,b)@{ρ@αXα|(Pr1(ρ)<Pr2(ρ))})&((b,c)@{ρ@αXα|(Pr1(ρ)<Pr2(ρ))})
  d vvvvc:#:.&1,<<.<>1 -2 -1
  d vvvvc::sPr1:sPr2,s=r<:.&2,<<.<>2 -1
  d vvvv<a4 -12 (b,c)
  d vvvv<a1 -1 ((a,b)@{ρ@αXα|(Pr1(ρ)<Pr2(ρ))})&((b,c)@{ρ@αXα|(Pr1(ρ)<Pr2(ρ))})
  d vvvvc:#:.&2,<<.<>1 -1 -5
  d vvvvc::sPr1:sPr2,s=r<:.&2,<<.<>2 -1
  d vvvvcs<t -5 -1
  d vvvvc::sPr1:sPr2,s=r<,<<.<>1 -1 c a
  d vvvv<a1 -1 ((a@α)&(b@α))&(c@α)
  d vvvvcc:#:.&,<<.<>2 -16 -13 -1
  d v<a1 -1 ord(α)
  d vc:sOrder:.&,<<.<>2 -22 -1
  d vv.i α s (s<α)&~(s={})
  d v<a1 -1 ord(α)
  d vvc:d<:.&1,<<.<>1 -2 x
  d v<a1 -1 ord(α)
  d vc<a6 -68 s
  d vcv<a1 -1 (s<α)&~(s={})
  d vcvc:#:u<sord@ord,v.t -3 -1
  d vcvc::.&2,.&,<sord_min -6 -1 n
  d vvcu<a4 -6 n n
  d v<a1 -1 ord(α)
  d vvc<a4 -8 ord_min(s)
  d v<a1 -1 ord(α)
  d vcvc:#:.&1,mp -1 -5
  d vcvc:#:<a6,v:#:>sXi,.t -4 -1
  d vcvc:.&2,vc::sPr1:sPr2,s=r<,<<.<>1 -7 n ord_min(s)
  d vvv:d{@|},<.<>2 α s ρ ρ αXα Pr1(ρ)<Pr2(ρ)
  d vvu<a4 -1 n (ord_min(s),n)
  d vv<a1 -1 (s<α)&~(s={})
  d v<a1 -1 ord(α)
  d vcvcv:c.&,.t -6 -5 -1
  d vcvc:.&1,.& -13 -1
  d vcvc<.Eirp -1 m ord_min(s)
  d vc:sWellOrder:.&,<<.<>2 -23 -1
  d u<a4 -1 #α #α
  d v:s{@|}cn,<<a8 -1 ρ #ρ #αX#α Pr1(ρ)<Pr2(ρ) 0
  d v:s{@|}cn,<<a8 -1 #ρ $ρ #αX#α Pr1(#ρ)<Pr2(#ρ) 0
  d <a4 -1 $α
  m sord_Well
  ```
  </details>

<a id="sdom&lt;&gt;"></a>
- 128. sdom<>:(#nf(\$x,\$y)∈dom(#nf(\$r,\$y)))↔(∃\$y:((#nf(\$x,\$y),\$y)∈torel(#nf(\$r,\$y))))
  <details>
  <summary><b>证明过程</b></summary>

  ```
  d vvv.i x r P (P@torel(r))&(Pr1(P)=x)
  d vvvc:::a7:storel,.=r@:d{@|},.<>t:.&1,<<.<>1 -1
  d vvvc::sispair:.&2,<<.<>1,<d()pr -1 #1 #2
  d vvvc:.&2,<<a8 -3 -1 0
  d vvvc::#:a7,.=r@:.&1,<<.<>1 -1 -3
  d vvvc:#:sispair_pair,.& -1 x Pr2(P)
  d vvv:::a7:storel,.=r@:d{@|},.<>t,<.<>2 x r P P r
  d vvu<a4 -1 P (x,Pr2(P))
  d vvv.t -3 -1
  d vvv.Erp x r P (x,y)@torel(r) y Pr2(P)
  d vvv.t -2 -1
  d vv<a1 -1 x@dom(r)
  d vv.i x r x@dom(r)
  d vvc:::a7:sdom,.=r@:d{|@},.<>t,<<.<>1 -1 P
  d vvc:.Emp,.Ee -3 -1
  d vvv.i x r y (x,y)@torel(r)
  d vvvc::sPr1:a7,.=r@:<storel_Pr1,<<.<>2 -1
  d vv:.V>nf,<<.<>1 -1
  d vv.<> -4 -1
  d u<a4 -1 #x #x
  d vu<a4 -1 #r #r
  d vv:#:.Ecn<>,.<>t -1 #y
  d vv:#:.Ecn<>,.<>t -1 $y
  d v<a4 -1 #nf($r,$y)
  d <a4 -1 #nf($x,$y)
  m sdom<>
  ```
  </details>

<a id="sXe"></a>
- 129. sXe:(\$x∈\$a)∧(\$y∈\$b)
  条件: (\$x,\$y)∈(\$aX\$b)
  <details>
  <summary><b>证明过程</b></summary>

  ```
  hyp ($x,$y)@($aX$b)
  d dX $a #m #n $b
  d <<a8 -1 0 -1
  d dUnion ($x,$y) # {{(#m,#n)|#n@$b}|#m@$a}
  d <<.<>1 -1 -2
  d vd{|@} # # #m $a {(#m,#n)|#n@$b}
  d v.<>i # ($x,$y)@#
  d v.<>r& -2 -1
  d .<>rE -1
  d <<.<>1 -1 -5
  d v.E&nf # #m (#m@$a)&({(#m,#n)|#n@$b}=#) ($x,$y)@#
  d .<>rE -1
  d <<.<>2 -1 -3
  d .Es -1
  d ee.&a -1
  d v.Enf& #m # #m@$a ({(#m,#n)|#n@$b}=#)&(($x,$y)@#)
  d .<>rE -1
  d <<.<>1 -1 -3
  d vva8 #m # # {(#m,#n)|#n@$b} ($x,$y)@# 0
  d vv>.=s #m # {(#m,#n)|#n@$b} #
  d vv.t -1 -2
  d vv.&m2 -1
  d v>.Emp -1
  d v>.Ee #m # ($x,$y)@{(#m,#n)|#n@$b}
  d v.t -2 -1
  d v>.&1 #m #m@$a (E#:(({(#m,#n)|#n@$b}=#)&(($x,$y)@#)))
  d v>.&2 #m #m@$a (E#:(({(#m,#n)|#n@$b}=#)&(($x,$y)@#)))
  d v.t -1 -3
  d vc.& -3 -1
  d .Emp -1 -12
  d vd{|@} #m ($x,$y) #n $b (#m,#n)
  d vvs()= #m #n #m #n $x $y
  d vv.<>i #m #n #n@$b
  d vv.<>r& -1 -2
  d v.<>rE -1
  d v.<>t -5 -1
  d v.<>i #m #m@$a
  d v.<>r& -1 -2
  d .<>rE -1
  d <<.<>1 -1 -10
  d v>e.&s #m #n #n@$b (#m=$x)&(#n=$y)
  d v>e.&a #m #n #m=$x #n=$y #n@$b
  d v.t -2 -1
  d v.Enf& #m #n #m=$x (#n=$y)&(#n@$b)
  d v<.<>1 -1
  d v.t -3 -1
  d v>.&1 #m #m@$a (E#n:((#n@$b)&((#m=$x)&(#n=$y))))
  d v>.&2 #m #m@$a (E#n:((#n@$b)&((#m=$x)&(#n=$y))))
  d v.t -1 -3
  d vc.& -3 -1
  d .Emp -1 -11
  d e.&s -1
  d e.&a -1
  d e.&s -1
  d e.&a -1
  d .Enf& #m (E#n:((#n=$y)&(#n@$b))) (#m@$a)&(#m=$x)
  d <<.<>1 -1 -2
  d .&1 -1
  d .&2 -2
  d va8 #n #n $y #n@$b 1
  d va8 #m #m $x #m@$a 1
  d v.cs -1
  d v.&m2 -1
  d v.&m2 -4
  d .Emp -2 -6
  d .Emp -2 -8
  d .Ee -2
  d .Ee -2
  d .& -2 -1
  m sXe
  ```
  </details>

<a id="s()&lt;&gt;pr"></a>
- 130. s()<>pr:(∃#nf(\$x,\$y):(∃\$y:(#nf(\$0,\$x,\$y)=(#nf(\$x,\$y),\$y))))↔(#nf(\$0,\$x,\$y)=(Pr1(#nf(\$0,\$x,\$y)),Pr2(#nf(\$0,\$x,\$y))))
  <details>
  <summary><b>证明过程</b></summary>

  ```
  d v.Erp c (Ey:(c=(x,y))) x Pr1(c)
  d v<a1 -1 c=(Pr1(c),Pr2(c))
  d v.Erp c c=(Pr1(c),y) y Pr2(c)
  d v<a1 -1 c=(Pr1(c),Pr2(c))
  d v.i c c=(Pr1(c),Pr2(c))
  d vcmp -2 -1
  d vcmp -5 -1
  d u<a4 -1 #0 #0
  d v>.Ecn #0 x (Ey:(#0=(x,y))) #x
  d v.t -2 -1
  d v>e.Ecn #0 #x y #0=(#x,y) #y
  d v.t -2 -1
  d v>e.Ecn #0 #x #y #0=(#x,#y) $y
  d v.t -2 -1
  d v>.Ecn #0 #x (E$y:(#0=(#x,$y))) #nf($x,$y)
  d v.t -2 -1
  d <a4 -1 #nf($0,$x,$y)
  d :d()pr,.<> -1
  m s()<>pr
  ```
  </details>

<a id="sX"></a>
- 131. sX:(\$x∈(\$aX\$b))↔((\$x=(Pr1(\$x),Pr2(\$x)))∧((Pr1(\$x)∈\$a)∧(Pr2(\$x)∈\$b)))
  <details>
  <summary><b>证明过程</b></summary>

  ```
  d d()pr #m# #n# $x
  d :>ee.=s,.t -1
  d <a1 -1 $x@($aX$b)
  d vvvd{|@} #p #m# #q #q #n# $b (#m#,#n#)
  d vvv<:a8,.cs -1 {(#m#,#n#)|#n#@$b} #p 0
  d vv<a4 -1 $x
  d vvc<.<>1 -1
  d vv<a1 -1 #m#@$a
  d vv.&m2 -1
  d vv.&m2 -1
  d vv:>:.&1,.&1,c.& -1
  d v>.Emp -1
  d <a1 -1 $x@($aX$b)
  d vd{|@} #p #p #m# $a {(#m#,#n#)|#n#@$b}
  d v:#:.<>i,.<>r& -1 $x@#p
  d <a1 -1 $x@($aX$b)
  d dUnion $x #p {{(#m#,#n#)|#n#@$b}|#m#@$a}
  d <a1 -1 $x@($aX$b)
  d dX $a #m# #n# $b
  d <a1 -1 $x@($aX$b)
  d .i $x@($aX$b)
  d c<<a8 -2 -1 -1
  d c<<.<>1 -5 -1
  d c<:.<>rE,<.<>1 -8 -1
  d ce<:.E&nf,<.<>2 -1
  d c.Emp -13 -1
  d c.Ee -1
  d ce<:.Enf&,<.<>2 -1
  d cee.&s -1
  d cee.&a -1
  d cee.&s -1
  d cee.&a -1
  d cee.&1 -1
  d cmp -31 -1
  d c<<a8 -1 -14 1
  d csXe -1
  d c.& -3 -1
  d :>>sXi,.&m2 Pr1($x) $a Pr2($x) $b
  d c<:a8,.cs -1 (Pr1($x),Pr2($x)) $x 1
  d .cs -1
  d :>.=s,.t -1
  d .&m2 -1
  d .<> -6 -1
  m sX
  ```
  </details>

<a id="sEquiv_biject"></a>
- 132. sEquiv_biject:Equiv(#nf(\$a,\$r),#nf(\$b,\$r))→(∃\$r:biject(\$r,#nf(\$a,\$r),#nf(\$b,\$r)))
  <details>
  <summary><b>证明过程</b></summary>

  ```
  d vvv.Erp a b r biject(r,a,b) r rI(aXb)
  d vvv<a1 -1 (Vx:((x@a)>(E!y:((y@b)&((x,y)@r)))))&(Vy:((y@b)>(E!x:((x@a)&((x,y)@r)))))
  d vvv.i a b r (Vx:((x@a)>(E!y:((y@b)&((x,y)@r)))))&(Vy:((y@b)>(E!x:((x@a)&((x,y)@r)))))
  d vvvc::<a6,<a6,<a6 -1 x y1 y2
  d vvvcvvv<a1 -1 (x,y1)@(rI(aXb))
  d vvvvvv.i a b r x y1 y2 (x,y1)@(rI(aXb))
  d vvv<a1 -1 (Vx:((x@a)>(E!y:((y@b)&((x,y)@r)))))&(Vy:((y@b)>(E!x:((x@a)&((x,y)@r)))))
  d vvvcvvvc::::dI,<<.<>1,.&2,sXe,.&1 -1
  d vvvcvvvc::.&1,.Ve,mp -4 -1
  d vvvcvvvc::dE!,<<.<>1,.&2 -1 y'
  d vvvcvvvc<a4 -1 y1
  d vvvcvvvc<a4 -1 y2
  d vvvcvvvc<a1 -1 (x,y2)@(rI(aXb))
  d vvvcvvvc::::dI,<<.<>1,.&2,sXe,.&2 -7
  d vvvcvvvc<a1 -1 (x,y2)@(rI(aXb))
  d vvvcvvvc<a1 -9 (x,y2)@(rI(aXb))
  d vvvvvv.i a b r x y1 y2 (x,y2)@(rI(aXb))
  d vvv<a1 -1 (Vx:((x@a)>(E!y:((y@b)&((x,y)@r)))))&(Vy:((y@b)>(E!x:((x@a)&((x,y)@r)))))
  d vvvcvvvc::::dI,<<.<>1,.&2,sXe,.&2 -1
  d vvvcvvv<a1 -1 (x,y1)@(rI(aXb))
  d vvvcvvv<a1 -3 (x,y1)@(rI(aXb))
  d vvvcvvvcc:#:::#:::dI,<<.<>1,.&1,.&::#:::dI,<<.<>1,.&1,.&,.&,mp -9 -7 -6 -2 -1
  d vvvc:soneval,<<.<>2 -1
  d vvvc:sisfunc:::sisrel:v>:sispair::s()<>pr:::sX:::dI,<<.<>1,.&2,<<.<>1,.&1,<<.<>2,<<.<>2,<<.<>2,.&,<<.<>2 -1 #
  d vvvvv.i a b r x y (x,y)@torel(rI(aXb))
  d vvv<a1 -1 (Vx:((x@a)>(E!y:((y@b)&((x,y)@r)))))&(Vy:((y@b)>(E!x:((x@a)&((x,y)@r)))))
  d vvvcvvc::a7:::sisrel:v>:sispair::s()<>pr:::sX:::dI,<<.<>1,.&2,<<.<>1,.&1,<<.<>2,<<.<>2,<<.<>2,<sisrel_torel=,.=r@,<<.<>1 -1 #
  d vvvcvvc:dI,<<.<>1 -1
  d vvvcvvc::.&2,sXe,.&1 -1
  d vvvcv<a1 -1 x@dom(rI(aXb))
  d vvvv.i a b r x x@dom(rI(aXb))
  d vvv<a1 -1 (Vx:((x@a)>(E!y:((y@b)&((x,y)@r)))))&(Vy:((y@b)>(E!x:((x@a)&((x,y)@r)))))
  d vvvcvc:sdom<>,<<.<>1 -1 y
  d vvvcvc:.Emp,.Ee -4 -1
  d vvvvv.i a b r x y (y@b)&((x,y)@r)
  d vvv<a1 -1 (Vx:((x@a)>(E!y:((y@b)&((x,y)@r)))))&(Vy:((y@b)>(E!x:((x@a)&((x,y)@r)))))
  d vvvcv<a1 -1 x@a
  d vvvv.i a b r x x@a
  d vvv<a1 -1 (Vx:((x@a)>(E!y:((y@b)&((x,y)@r)))))&(Vy:((y@b)>(E!x:((x@a)&((x,y)@r)))))
  d vvvcvc<a6 -1 y
  d vvvcvcv<a1 -1 (y@b)&((x,y)@r)
  d vvvcvcvc:dI::.&2::#:.&1,sXi,.&,<<.<>2 -5 -1 -5
  d vvvcvcvc::a7:::sisrel:v>:sispair::s()<>pr:::sX:::dI,<<.<>1,.&2,<<.<>1,.&1,<<.<>2,<<.<>2,<<.<>2,<sisrel_torel=,.=r@,<<.<>2 -1 #
  d vvvcvcvc:sdom<>:.Ei,<<.<>2 -1
  d vvvc<a6 -42 x
  d vvvcv<a1 -1 x@a
  d vvvcvc::.&1,.Ve,mp -1 -8
  d vvvcvc::dE!,<<.<>1,.&1 -1 #
  d vvvcvc:.Emp,.Ee -5 -1
  d vvvcv.<> -16 -1
  d vvvc<sext -1
  d vvvc:sfuncon:.&,<<.<>2 -28 -1
  d vvvvv.i a b r y x (x,y)@torel(rI(aXb))
  d vvv<a1 -1 (Vx:((x@a)>(E!y:((y@b)&((x,y)@r)))))&(Vy:((y@b)>(E!x:((x@a)&((x,y)@r)))))
  d vvvcvvc::a7:::sisrel:v>:sispair::s()<>pr:::sX:::dI,<<.<>1,.&2,<<.<>1,.&1,<<.<>2,<<.<>2,<<.<>2,<sisrel_torel=,.=r@,<<.<>1 -1 #
  d vvvcvvc::::dI,<<.<>1,.&2,sXe,.&2 -1
  d vvvcv<a1 -1 y@range(rI(aXb))
  d vvvv.i a b r y y@range(rI(aXb))
  d vvv<a1 -1 (Vx:((x@a)>(E!y:((y@b)&((x,y)@r)))))&(Vy:((y@b)>(E!x:((x@a)&((x,y)@r)))))
  d vvvcvc:srange<>,<<.<>1 -1 x
  d vvvcvc:.Emp,.Ee -4 -1
  d vvvvv.i a b r y x (x@a)&((x,y)@r)
  d vvv<a1 -1 (Vx:((x@a)>(E!y:((y@b)&((x,y)@r)))))&(Vy:((y@b)>(E!x:((x@a)&((x,y)@r)))))
  d vvvcv<a1 -1 y@b
  d vvvv.i a b r y y@b
  d vvv<a1 -1 (Vx:((x@a)>(E!y:((y@b)&((x,y)@r)))))&(Vy:((y@b)>(E!x:((x@a)&((x,y)@r)))))
  d vvvcvc<a6 -1 x
  d vvvcvcv<a1 -1 (x@a)&((x,y)@r)
  d vvvcvcvc:dI::.&2::.&1,sXi,.&,<<.<>2 -5 -5 -1
  d vvvcvcvc::a7:::sisrel:v>:sispair::s()<>pr:::sX:::dI,<<.<>1,.&2,<<.<>1,.&1,<<.<>2,<<.<>2,<<.<>2,<sisrel_torel=,.=r@,<<.<>2 -1 #
  d vvvcvcvc:srange<>:.Ei,<<.<>2 -1
  d vvvc<a6 -69 y
  d vvvcv<a1 -1 y@b
  d vvvcvc::.&2,.Ve,mp -1 -8
  d vvvcvc::dE!,<<.<>1,.&1 -1 #
  d vvvcvc:.Emp,.Ee -5 -1
  d vvvcv.<> -16 -1
  d vvvc<sext -1
  d vvvc::<a6,<a6,<a6 -76 y x1 x2
  d vvvcvvv<a1 -1 ((y,x1)@relinv(rI(aXb)))&((y,x2)@relinv(rI(aXb)))
  d vvvvvv.i a b r y x1 x2 ((y,x1)@relinv(rI(aXb)))&((y,x2)@relinv(rI(aXb)))
  d vvv<a1 -1 (Vx:((x@a)>(E!y:((y@b)&((x,y)@r)))))&(Vy:((y@b)>(E!x:((x@a)&((x,y)@r)))))
  d vvvcvvvc:srelinv@:.&1,<<.<>2 -1
  d vvvcvvvc::::dI,<<.<>1,.&2,sXe,.&2 -1
  d vvvcvvvc::.&2,.Ve,mp -5 -1
  d vvvcvvvc::dE!,<<.<>1,.&2 -1 x'
  d vvvcvvvc<a4 -1 x1
  d vvvcvvvc<a4 -1 x2
  d vvvcvvvc:srelinv@:.&2,<<.<>2 -7
  d vvvcvvvc:#:::::::dI,<<.<>1,.&2,sXe,.&1:::dI,<<.<>1,.&1,.&::::::dI,<<.<>1,.&2,sXe,.&1:::dI,<<.<>1,.&1,.&,.&,mp -2 -7 -7 -1 -1
  d vvvcvvv.&m1 -1
  d vvvc:soneval,<<.<>2 -1
  d vvvc:sbiject::.&,.&,<<.<>2 -41 -15 -1
  d vvvcmp -92 -1
  d vv<a1 -1 Equiv(a,b)
  d vv.i a b Equiv(a,b)
  d vvc:sEquiv,<<.<>1 -1 r x y
  d vvc:.Emp,.Ee -3 -1
  d u<a4 -1 #a #a
  d vu<a4 -1 #b #b
  d vvc.Ecn -1 #r
  d vvc.Ecn -1 $r
  d v<a4 -1 #nf($b,$r)
  d <a4 -1 #nf($a,$r)
  m sEquiv_biject
  ```
  </details>

---

> 第 4/6 篇。正文中的 `$` 已转义为 `\$`, 不会触发公式渲染; 代码块内为原文。
> 命令可直接粘贴进游戏命令框；编号是相对编号，从空定理表开始逐行执行即可复现。


- [第一章 命题逻辑](https://hedgedoc.envs.net/IU_LnfotQT2iZjdZId9YFw)
- [第二章 一阶逻辑](https://hedgedoc.envs.net/L8W6ggVbSAOvS451Gs6PHw)
- [第三章 皮亚诺算术](https://hedgedoc.envs.net/oFtjqCXESCirxALGiuvRbw)
- [第四章 ZFC](https://hedgedoc.envs.net/ljOPRep8Qi6hXUek3BvMSg)
- [第五章 数系](https://hedgedoc.envs.net/zvcyamTRRwaRHnGHfEh2kQ)
- [第六章 类型论Σ依赖和前后](https://hedgedoc.envs.net/VlrYi5xMRxqt1FsZgqX_5A)
- [第七章 类型论W良基树前后](https://hedgedoc.envs.net/swx1zhnqS1ShQBuEbePFNQ)
- [第八章 同伦类型论(第1部分)](https://hedgedoc.envs.net/sCGKhuBrSzyRVRMCHG_X1g)
- [第八章 同伦类型论(第2部分)](https://hedgedoc.envs.net/H0kQsIfGQYSLwB-WUnLYxQ)
- [附录](https://hedgedoc.envs.net/h0sDOLJdRUy0TUkqEKNT3g)

# Deductrium 攻略 · 良序定理（第 5/6 篇）

> 承接第 4 篇；本篇：133. sEquiv_Well ～ 134. sWell_all。
> 第 1 篇有前言、符号定义与完整定理栈。

## 证明（续）

<a id="sEquiv_Well"></a>
- 133. sEquiv_Well:WellOrder(#nf(\$x,\$f),\$r)→(Equiv(#nf(\$x,\$f),#nf(\$y,\$f))→(∃\$f:WellOrder(#nf(\$y,\$f),\$f)))
  <details>
  <summary><b>证明过程</b></summary>

  ```
  d vvvvvvvvvd{@|} x y r f a b u v ρ ρ yXy (Em:(En:((((m,Pr1(ρ))@f)&((n,Pr2(ρ))@f))&((m,n)@r))))
  d vvvvvvvv<a4 -1 (a,b)
  d vvvvvvvv<a1 -1 (u,v)@r
  d vvvvvvvv<a1 -1 (v,b)@torel(f)
  d vvvvvvv<a1 -1 (u,a)@torel(f)
  d vvvv<a1 -1 biject(f,x,y)
  d vvvv.i x y r f biject(f,x,y)
  d vvvvc:<a6,<a6 -1 a b
  d vvvvcvv<a6 -1 u
  d vvvvcvvv<a6 -1 v
  d vvvvcvvv<a1 -1 (u,a)@torel(f)
  d vvvvvvv.i x y r f a b u (u,a)@torel(f)
  d vvvvvvvc<a6 -1 v
  d vvvvvvvcv:srange<>:.Ei,<<.<>2 -1
  d vvvv<a1 -1 biject(f,x,y)
  d vvvvcvvvcv::a7::::sbiject,<<.<>1,.&1,.&2,.=r@,<<.<>1 -5 -1
  d vvvvcvvvcv<a1 -1 (u,v)@r
  d vvvvcvvvcv<a1 -1 (v,b)@torel(f)
  d vvvvcvvvv<a1 -9 (v,b)@torel(f)
  d vvvvvvvv.i x y r f a b u v (v,b)@torel(f)
  d vvvvvvvvc:srange<>:.Ei,<<.<>2 -1
  d vvvv<a1 -1 biject(f,x,y)
  d vvvvcvvvvc::a7::::sbiject,<<.<>1,.&1,.&2,.=r@,<<.<>1 -4 -1
  d vvvvcvvvvc<a1 -1 (u,v)@r
  d vvvvcvvv<a1 -1 (u,a)@torel(f)
  d vvvvvvvv.Erp x y r f a b u v (En:((((m,Pr1((a,b)))@f)&((n,Pr2((a,b)))@f))&((m,n)@r))) m u
  d vvvvvvvv<a1 -1 (u,v)@r
  d vvvvvvvv<a1 -1 (v,b)@torel(f)
  d vvvvvvv<a1 -1 (u,a)@torel(f)
  d vvvvvvvv.Erp x y r f a b u v (((u,Pr1((a,b)))@f)&((n,Pr2((a,b)))@f))&((u,n)@r) n v
  d vvvvvvvv<a1 -1 (u,v)@r
  d vvvvvvvv<a1 -1 (v,b)@torel(f)
  d vvvvvvv<a1 -1 (u,a)@torel(f)
  d vvvvvvvvv>::::a7:storel,.=r@:d{@|},.<>t,<<.<>1,.&1 x y r f a b u v P P f
  d vvvvvvvv<a4 -1 (u,a)
  d vvvvvvv<a1 -1 (u,a)@torel(f)
  d vvvvvvvcvmp -1 -24
  d vvvvvvvcv:::a7:sPr1,s=r():a7,.=r@,<<.<>1 -1 b
  d vvvvvvvcv<a1 -1 (u,v)@r
  d vvvvvvvcv<a1 -1 (v,b)@torel(f)
  d vvvvvvvv<a4 -7 (v,b)
  d vvvvvvvv<a1 -1 (v,b)@torel(f)
  d vvvvvvvvcmp -1 -23
  d vvvvvvvvc:::a7:sPr2,s=r():a7,.=r@,<<.<>1 -1 a
  d vvvvvvvvc<a1 -1 (u,v)@r
  d vvvvvvv<a1 -1 (u,a)@torel(f)
  d vvvvvvvv.i x y r f a b u v (u,v)@r
  d vvvvvvvv<a1 -1 (v,b)@torel(f)
  d vvvvvvv<a1 -1 (u,a)@torel(f)
  d vvvvvvvcvcc:#::.&,.&,mp -17 -10 -4 -1
  d vvvvvvvcvccmp -22 -1
  d vvvv<a1 -1 biject(f,x,y)
  d vvvvcvvvcvcc:#::sXi,.&,<<.<>2 -47 -35 -28 -1
  d vvvvcvvvcvcc.|1 -1 (b,a)@{ρ@yXy|(Em:(En:((((m,Pr1(ρ))@f)&((n,Pr2(ρ))@f))&((m,n)@r))))}
  d vvv<a1 -1 WellOrder(x,r)
  d vvvvvvvvvd{@|} x y r f a b u v ρ ρ yXy (Em:(En:((((m,Pr1(ρ))@f)&((n,Pr2(ρ))@f))&((m,n)@r))))
  d vvvvvvvv<a4 -1 (b,a)
  d vvvvvvvv<a1 -1 (v,u)@r
  d vvvvvvvv<a1 -1 (v,b)@torel(f)
  d vvvvvvv<a1 -1 (u,a)@torel(f)
  d vvvv<a1 -1 biject(f,x,y)
  d vvvvvvvvc:srange<>:.Ei,<<.<>2 -42
  d vvvv<a1 -1 biject(f,x,y)
  d vvvvcvvvvc::a7::::sbiject,<<.<>1,.&1,.&2,.=r@,<<.<>1 -45 -1
  d vvvvcvvvvc<a1 -1 (v,u)@r
  d vvvvcvvv<a1 -1 (u,a)@torel(f)
  d vvvvvvvcv:srange<>:.Ei,<<.<>2 -54
  d vvvv<a1 -1 biject(f,x,y)
  d vvvvcvvvcv::a7::::sbiject,<<.<>1,.&1,.&2,.=r@,<<.<>1 -58 -1
  d vvvvcvvvcv<a1 -1 (v,u)@r
  d vvvvcvvvcv<a1 -1 (v,b)@torel(f)
  d vvvvvvvvv>::::a7:storel,.=r@:d{@|},.<>t,<<.<>1,.&1 x y r f a b u v P P f
  d vvvvvvvv<a4 -1 (v,b)
  d vvvvvvvv<a1 -1 (v,b)@torel(f)
  d vvvvvvvvcmp -1 -55
  d vvvvvvvvc:::a7:sPr1,s=r():a7,.=r@,<<.<>1 -1 a
  d vvvvvvvvc<a1 -1 (v,u)@r
  d vvvvvvv<a1 -1 (u,a)@torel(f)
  d vvvvvvvv<a4 -7 (u,a)
  d vvvvvvv<a1 -1 (u,a)@torel(f)
  d vvvvvvvcvmp -1 -68
  d vvvvvvvcv:::a7:sPr2,s=r():a7,.=r@,<<.<>1 -1 b
  d vvvvvvvcv<a1 -1 (v,u)@r
  d vvvvvvvcv<a1 -1 (v,b)@torel(f)
  d vvvvvvvv.i x y r f a b u v (v,u)@r
  d vvvvvvvv<a1 -1 (v,b)@torel(f)
  d vvvvvvv<a1 -1 (u,a)@torel(f)
  d vvvvvvvcvcc:.&,.& -10 -4 -1
  d vvvvvvvcvcc<.Eirp -1 n u
  d vvvvvvvcvcc<.Eirp -1 m v
  d vvvv<a1 -1 biject(f,x,y)
  d vvvvcvvvcvcc:#::sXi,.&,<<.<>2 -31 -26 -21 -1
  d vvvvcvvvcvcc.|2 -1 (a,b)@{ρ@yXy|(Em:(En:((((m,Pr1(ρ))@f)&((n,Pr2(ρ))@f))&((m,n)@r))))}
  d vvv<a1 -1 WellOrder(x,r)
  d vvv.i x y r WellOrder(x,r)
  d vvvc<a6 -1 f
  d vvvcv:<a6,<a6 -1 a b
  d vvvcvvv<a6 -1 u
  d vvvcvvvv<a6 -1 v
  d vvvcvvvvv:sOrder:::sWellOrder,<<.<>1,.&1,<<.<>1 -1 u v #
  d vvvcvvvvv<a1 -1 (v,b)@torel(f)
  d vvvcvvvv<a1 -1 (u,a)@torel(f)
  d vvvcv<a1 -1 biject(f,x,y)
  d vvvvvvvcv:sdom<>:.Ei,<<.<>2 -91
  d vvvv<a1 -1 biject(f,x,y)
  d vvvvcvvvcv::a7:::sfuncon::::sbiject,<<.<>1,.&1,.&1,<<.<>1,.&2,.=r@,<<.<>1 -95 -1
  d vvvvcvvvcv<a1 -1 (v,b)@torel(f)
  d vvv<a1 -1 WellOrder(x,r)
  d vvvvvvvvc:sdom<>:.Ei,<<.<>2 -89
  d vvvv<a1 -1 biject(f,x,y)
  d vvvvcvvvvc::a7:::sfuncon::::sbiject,<<.<>1,.&1,.&1,<<.<>1,.&2,.=r@,<<.<>1 -92 -1
  d vvvvcvvv<a1 -1 (u,a)@torel(f)
  d vvv<a1 -1 WellOrder(x,r)
  d vvvcvcvvvcvc:::.&1,.Ve,.Ve:.&,mp -11 -6 -1
  d vvvcvcvvvcvc:#:#:.&1,<.|m -60 -21 -1
  d vvvvcvvvv:<a6,<a6 -106 m n
  d vvvvcvvvvvv:<a6,<a6 -1 m' n'
  d vvvvcvvvvvvvv<a1 -1 (((m',Pr1((b,a)))@f)&((n',Pr2((b,a)))@f))&((m',n')@r)
  d vvvvcvvvvvv<a1 -1 (((m,Pr1((a,b)))@f)&((n,Pr2((a,b)))@f))&((m,n)@r)
  d vvv<a1 -1 WellOrder(x,r)
  d vvvcvvvvv:<a6,<a6 -22 m n
  d vvvcvvvvvvv:<a6,<a6 -1 m' n'
  d vvvcvvvvvvv<a1 -1 (((m,Pr1((a,b)))@f)&((n,Pr2((a,b)))@f))&((m,n)@r)
  d vvvcv<a1 -1 biject(f,x,y)
  d vvvvcvvvvvv<a1 -8 (((m,Pr1((a,b)))@f)&((n,Pr2((a,b)))@f))&((m,n)@r)
  d vvvvvvvvvvvvv::a7:storel,.=r@:d{@|},.<>t x y r f a b u v m n m' n' P P f
  d vvvvvvvvvvvv<a4 -1 (m,a)
  d vvvvvvvvvv<a1 -1 (((m,Pr1((a,b)))@f)&((n,Pr2((a,b)))@f))&((m,n)@r)
  d vvvvvvvvvv.i x y r f a b u v m n (((m,Pr1((a,b)))@f)&((n,Pr2((a,b)))@f))&((m,n)@r)
  d vvvvvvvvvvc:<a6,<a6 -1 m' n'
  d vvvvvvvvvvcvv:::a7:sPr1,s=r():a7,.=r@::.&1,.&1,<<.<>2 -1
  d vvvvvvvvvvcvv:#::#:sispair_pair,.&,<<.<>2 -4 -1
  d vvvvvvvvvvcvv:sdom<>:.Ei,<<.<>2 -1
  d vvvv<a1 -1 biject(f,x,y)
  d vvvvcvvvvvvcvv::a7:::sfuncon::::sbiject,<<.<>1,.&1,.&1,<<.<>1,.&2,.=r@,<<.<>1 -10 -1
  d vvv<a1 -1 WellOrder(x,r)
  d vvvvvvvvvvvv<a4 -11 (n,b)
  d vvvvvvvvvv<a1 -1 (((m,Pr1((a,b)))@f)&((n,Pr2((a,b)))@f))&((m,n)@r)
  d vvvvvvvvvvcvv:::a7:sPr2,s=r():a7,.=r@::.&1,.&2,<<.<>2 -9
  d vvvvvvvvvvcvv:#::#:sispair_pair,.&,<<.<>2 -2 -1
  d vvvvvvvvvvcvv:sdom<>:.Ei,<<.<>2 -1
  d vvvv<a1 -1 biject(f,x,y)
  d vvvvcvvvvvvcvv::a7:::sfuncon::::sbiject,<<.<>1,.&1,.&1,<<.<>1,.&2,.=r@,<<.<>1 -18 -1
  d vvv<a1 -1 WellOrder(x,r)
  d vvvcvcvvvvvvcvv:#:.&,<::::sOrder:::sWellOrder,<<.<>1,.&1,<<.<>1,.&1,.Ve,.Ve -21 -9 -1 #
  d vvvcvcvvvvvvcvv<a1 -1 (((m',Pr1((b,a)))@f)&((n',Pr2((b,a)))@f))&((m',n')@r)
  d vvvvvvvvvvcvv.&2 -17
  d vvvvvvvvvvcvv<a1 -1 (((m',Pr1((b,a)))@f)&((n',Pr2((b,a)))@f))&((m',n')@r)
  d vvvv<a1 -1 biject(f,x,y)
  d vvv<a1 -1 WellOrder(x,r)
  d vvvvvvvvvvvv.i x y r f a b u v m n m' n' (((m',Pr1((b,a)))@f)&((n',Pr2((b,a)))@f))&((m',n')@r)
  d vvvvvvvvvvvvc:::a7:sPr1,s=r():a7,.=r@::.&1,.&1,<<.<>2 -1
  d vvvvvvvvvvvvc:srelinv@,<<.<>1 -1
  d vvvvvvvvvv<a1 -1 (((m,Pr1((a,b)))@f)&((n,Pr2((a,b)))@f))&((m,n)@r)
  d vvvv<a1 -1 biject(f,x,y)
  d vvvvvvvvvvcvv:srelinv@,<<.<>1 -17
  d vvvvvvvvvvcvv<a1 -1 (((m',Pr1((b,a)))@f)&((n',Pr2((b,a)))@f))&((m',n')@r)
  d vvvv<a1 -1 biject(f,x,y)
  d vvvvcvvvvvvcvvc<<::::soneval:::sbiject,<<.<>1,.&2,<<.<>1,.Ve,.Ve,.Ve -40 -4 -1
  d vvvvvvvvvvcvv:srelinv@,<<.<>1 -29
  d vvvvvvvvvvcvv<a1 -1 (((m',Pr1((b,a)))@f)&((n',Pr2((b,a)))@f))&((m',n')@r)
  d vvvv<a1 -1 biject(f,x,y)
  d vvvvvvvvvvvvc:::a7:sPr2,s=r():a7,.=r@::.&1,.&2,<<.<>2 -12
  d vvvvvvvvvvvvc:srelinv@,<<.<>1 -1
  d vvvvvvvvvv<a1 -1 (((m,Pr1((a,b)))@f)&((n,Pr2((a,b)))@f))&((m,n)@r)
  d vvvv<a1 -1 biject(f,x,y)
  d vvvvcvvvvvvcvvc<<::::soneval:::sbiject,<<.<>1,.&2,<<.<>1,.Ve,.Ve,.Ve -48 -5 -1
  d vvvvvvvvvv<a1 -17 (((m,Pr1((a,b)))@f)&((n,Pr2((a,b)))@f))&((m,n)@r)
  d vvvv<a1 -1 biject(f,x,y)
  d vvvvcvvvvvvcvvc:::#:.=s,s=r():a7,.=r@:.&2,<<.<>1 -11 -3 -1
  d vvv<a1 -1 WellOrder(x,r)
  d vvvcvcvvvvvvcvvc:.&2:.&,mp -26 -22 -1
  d vvvvvvvvvvcvv<a1 -42 (((m',Pr1((b,a)))@f)&((n',Pr2((b,a)))@f))&((m',n')@r)
  d vvvv<a1 -1 biject(f,x,y)
  d vvv<a1 -1 WellOrder(x,r)
  d vvvcvcvvvvvvcvvc<<a8 -4 -1 0
  d vvvvvvvvvvcvv<a1 -38 (((m',Pr1((b,a)))@f)&((n',Pr2((b,a)))@f))&((m',n')@r)
  d vvvv<a1 -1 biject(f,x,y)
  d vvv<a1 -1 WellOrder(x,r)
  d vvvcvcvvvvvvcvvc<<::::soneval:::sisfunc:::sfuncon::::sbiject,<<.<>1,.&1,.&1,<<.<>1,.&1,<<.<>1,.&2,<<.<>1,.Ve,.Ve,.Ve -60 -4 -1
  d vvvcvcvvvv<a1 -1 ((a,b)@{ρ@yXy|(Em:(En:((((m,Pr1(ρ))@f)&((n,Pr2(ρ))@f))&((m,n)@r))))})&((b,a)@{ρ@yXy|(Em:(En:((((m,Pr1(ρ))@f)&((n,Pr2(ρ))@f))&((m,n)@r))))})
  d vvvvvvvvvd{@|} x y r f a b u v ρ ρ yXy (Em:(En:((((m,Pr1(ρ))@f)&((n,Pr2(ρ))@f))&((m,n)@r))))
  d vvvvvvvv<a4 -1 (a,b)
  d vvvvvvvv<a1 -1 ((a,b)@{ρ@yXy|(Em:(En:((((m,Pr1(ρ))@f)&((n,Pr2(ρ))@f))&((m,n)@r))))})&((b,a)@{ρ@yXy|(Em:(En:((((m,Pr1(ρ))@f)&((n,Pr2(ρ))@f))&((m,n)@r))))})
  d vvvvvvvv.i x y r f a b u v ((a,b)@{ρ@yXy|(Em:(En:((((m,Pr1(ρ))@f)&((n,Pr2(ρ))@f))&((m,n)@r))))})&((b,a)@{ρ@yXy|(Em:(En:((((m,Pr1(ρ))@f)&((n,Pr2(ρ))@f))&((m,n)@r))))})
  d vvvvvvvvc:#:.&1,<<.<>1 -2 -1
  d vvvvvvvvc.&2 -1
  d vvvv<a1 -1 biject(f,x,y)
  d vvv<a1 -1 WellOrder(x,r)
  d vvvcvcvvvvc:sEmp2,:.Ee,.Ee -9 -1
  d vvvvvvvv<a4 -9 (b,a)
  d vvvvvvvv<a1 -1 ((a,b)@{ρ@yXy|(Em:(En:((((m,Pr1(ρ))@f)&((n,Pr2(ρ))@f))&((m,n)@r))))})&((b,a)@{ρ@yXy|(Em:(En:((((m,Pr1(ρ))@f)&((n,Pr2(ρ))@f))&((m,n)@r))))})
  d vvvvvvvvc:#:.&2,<<.<>1 -1 -8
  d vvvvvvvvc.&2 -1
  d vvvvvvvvc.Ecn -1 m'
  d vvvvvvvvce.Ecn -1 n'
  d vvvv<a1 -1 biject(f,x,y)
  d vvv<a1 -1 WellOrder(x,r)
  d vvvcvcvvvvc:sEmp2,:.Ee,.Ee -9 -1
  d vvvcvcvvvv<a1 -1 (v,b)@torel(f)
  d vvvcvcvvv<a1 -1 (u,a)@torel(f)
  d vvvcvcvvvcvc.& -87 -1
  d vvvcvcvv<a1 -1 (a@y)&(b@y)
  d vvvvcvv:sbiject,<<.<>1 -196
  d vvvvcvv<a1 -1 (a@y)&(b@y)
  d vvvvvv.i x y r f a b (a@y)&(b@y)
  d vvvv<a1 -1 biject(f,x,y)
  d vvvvcvvc::a7::.&1,.&2,.=r@:.&1,<<.<>2 -3 -1
  d vvvvcvvc:srange<>,<<.<>1 -1 u
  d vvv<a1 -1 WellOrder(x,r)
  d vvvcvcvvc:.Emp,.Ee -8 -1
  d vvvvcvvc::a7::.&1,.&2,.=r@:.&2,<<.<>2 -7 -5
  d vvvvcvvc:srange<>,<<.<>1 -1 v
  d vvv<a1 -1 WellOrder(x,r)
  d vvvcvcvvc:.Emp,.Ee -4 -1
  d vvvvvvvvvvvvd{@|} x y r f a b c m n m' n' ρ ρ yXy (Em:(En:((((m,Pr1(ρ))@f)&((n,Pr2(ρ))@f))&((m,n)@r))))
  d vvvvvvvvvvv<a4 -1 (a,c)
  d vvvvvvvvvvv<a1 -1 (((m',Pr1((b,c)))@f)&((n',Pr2((b,c)))@f))&((m',n')@r)
  d vvvvvvvvv<a1 -1 (((m,Pr1((a,b)))@f)&((n,Pr2((a,b)))@f))&((m,n)@r)
  d vvvvvvv<a1 -1 ((a@y)&(b@y))&(c@y)
  d vvvv<a1 -1 biject(f,x,y)
  d vvv<a1 -1 WellOrder(x,r)
  d vvvvvvv.i x y r f a b c ((a@y)&(b@y))&(c@y)
  d vvvvvvvc:<a6,<a6 -1 m n
  d vvvvvvvcvv:<a6,<a6 -1 m' n'
  d vvvvvvvcvvvv::.&1,.&1:.&2,sXi -1 -1
  d vvvvvvvcvvvv<a1 -1 (((m',Pr1((b,c)))@f)&((n',Pr2((b,c)))@f))&((m',n')@r)
  d vvvvvvvcvv<a1 -1 (((m,Pr1((a,b)))@f)&((n,Pr2((a,b)))@f))&((m,n)@r)
  d vvvv<a1 -1 biject(f,x,y)
  d vvv<a1 -1 WellOrder(x,r)
  d vvvvvvvvv.i x y r f a b c m n (((m,Pr1((a,b)))@f)&((n,Pr2((a,b)))@f))&((m,n)@r)
  d vvvvvvvvvc:<a6,<a6 -1 m' n'
  d vvvvvvvvvcvv:::a7:sPr1,s=r():a7,.=r@::.&1,.&1,<<.<>2 -1
  d vvvvvvvvvcvv:::a7:sPr1,s=r():a7,.=r@,<<.<>1 -1 c
  d vvvvvvvvvcvv<a1 -1 (((m',Pr1((b,c)))@f)&((n',Pr2((b,c)))@f))&((m',n')@r)
  d vvvv<a1 -1 biject(f,x,y)
  d vvv<a1 -1 WellOrder(x,r)
  d vvvvvvvvvvv.i x y r f a b c m n m' n' (((m',Pr1((b,c)))@f)&((n',Pr2((b,c)))@f))&((m',n')@r)
  d vvvvvvvvvvvc:::a7:sPr2,s=r():a7,.=r@::.&1,.&2,<<.<>2 -1
  d vvvvvvvvvvvc:::a7:sPr2,s=r():a7,.=r@,<<.<>1 -1 a
  d vvvvvvvvv<a1 -1 (((m,Pr1((a,b)))@f)&((n,Pr2((a,b)))@f))&((m,n)@r)
  d vvvv<a1 -1 biject(f,x,y)
  d vvv<a1 -1 WellOrder(x,r)
  d vvvcv::<a6,<a6,<a6 -148 a b c
  d vvvcvvvv:<a6,<a6 -1 m n
  d vvvcvvvvvv:<a6,<a6 -1 m' n'
  d vvvcvvvvvvvv<a1 -1 (((m',Pr1((b,c)))@f)&((n',Pr2((b,c)))@f))&((m',n')@r)
  d vvvcvvvvvv<a1 -1 (((m,Pr1((a,b)))@f)&((n,Pr2((a,b)))@f))&((m,n)@r)
  d vvvcv<a1 -1 biject(f,x,y)
  d vvvvc::<a6,<a6,<a6 -243 a b c
  d vvvvcvvv:<a6,<a6 -1 m n
  d vvvvcvvvvv:<a6,<a6 -1 m' n'
  d vvvvcvvvvv<a1 -1 (((m,Pr1((a,b)))@f)&((n,Pr2((a,b)))@f))&((m,n)@r)
  d vvvvvvvvvvvv::a7:storel,.=r@:d{@|},.<>t x y r f a b c m n m' n' P P f
  d vvvvvvvvvvv<a4 -1 (m,Pr1((a,b)))
  d vvvvvvvvv<a1 -1 (((m,Pr1((a,b)))@f)&((n,Pr2((a,b)))@f))&((m,n)@r)
  d vvvvvvvvvcvv:#:::.&1,.&1:sispair_pair,.&,<<.<>2 -1 -25
  d vvvvvvvvvcvv<.Eirp -1 P Pr1((a,b))
  d vvvvvvvvvcvv:sdom<>,<<.<>2 -1
  d vvvv<a1 -1 biject(f,x,y)
  d vvvvcvvvvvcvv::a7:::sfuncon::::sbiject,<<.<>1,.&1,.&1,<<.<>1,.&2,.=r@,<<.<>1 -8 -1
  d vvvvcvvvvvcvv<a1 -1 (((m',Pr1((b,c)))@f)&((n',Pr2((b,c)))@f))&((m',n')@r)
  d vvv<a1 -1 WellOrder(x,r)
  d vvvvvvvvvvv<a4 -10 (n,Pr2((a,b)))
  d vvvvvvvvv<a1 -1 (((m,Pr1((a,b)))@f)&((n,Pr2((a,b)))@f))&((m,n)@r)
  d vvvvvvvvvcvv:#:::.&1,.&2:sispair_pair,.&,<<.<>2 -1 -34
  d vvvvvvvvvcvv<.Eirp -1 P Pr2((a,b))
  d vvvvvvvvvcvv:sdom<>,<<.<>2 -1
  d vvvv<a1 -1 biject(f,x,y)
  d vvvvcvvvvvcvv::a7:::sfuncon::::sbiject,<<.<>1,.&1,.&1,<<.<>1,.&2,.=r@,<<.<>1 -17 -1
  d vvvvcvvvvvcvv<a1 -1 (((m',Pr1((b,c)))@f)&((n',Pr2((b,c)))@f))&((m',n')@r)
  d vvv<a1 -1 WellOrder(x,r)
  d vvvvcvvvvvvv<a1 -21 (((m',Pr1((b,c)))@f)&((n',Pr2((b,c)))@f))&((m',n')@r)
  d vvvvvvvvvvv<a4 -20 (n',Pr2((b,c)))
  d vvvvvvvvvvv<a1 -1 (((m',Pr1((b,c)))@f)&((n',Pr2((b,c)))@f))&((m',n')@r)
  d vvvvvvvvvvvc:#:::.&1,.&2:sispair_pair,.&,<<.<>2 -1 -38
  d vvvvvvvvvvvc<.Eirp -1 P Pr2((b,c))
  d vvvvvvvvvvvc:sdom<>,<<.<>2 -1
  d vvvv<a1 -1 biject(f,x,y)
  d vvvvcvvvvvvvc::a7:::sfuncon::::sbiject,<<.<>1,.&1,.&1,<<.<>1,.&2,.=r@,<<.<>1 -7 -1
  d vvvvcvvvvv<a1 -1 (((m,Pr1((a,b)))@f)&((n,Pr2((a,b)))@f))&((m,n)@r)
  d vvv<a1 -1 WellOrder(x,r)
  d vvvcvcvvvvvcvvc:#::.&,.&,<:::::sOrder:::sWellOrder,<<.<>1,.&1,<<.<>1,.&2,.Ve,.Ve,.Ve -34 -20 -11 -1
  d vvvvvvvvvcvv<a1 -52 (((m',Pr1((b,c)))@f)&((n',Pr2((b,c)))@f))&((m',n')@r)
  d vvvv<a1 -1 biject(f,x,y)
  d vvv<a1 -1 WellOrder(x,r)
  d vvvvcvvvvv<a1 -14 (((m,Pr1((a,b)))@f)&((n,Pr2((a,b)))@f))&((m,n)@r)
  d vvvvvvvvvvvc:::a7:sPr1,s=r():a7,.=r@::.&1,.&1,<<.<>2 -50
  d vvvvvvvvvvvc:srelinv@,<<.<>1 -1
  d vvvvvvvvv<a1 -1 (((m,Pr1((a,b)))@f)&((n,Pr2((a,b)))@f))&((m,n)@r)
  d vvvv<a1 -1 biject(f,x,y)
  d vvvvvvvvvcvv:::a7:sPr2,s=r():a7,.=r@::.&1,.&2,<<.<>2 -60
  d vvvvvvvvvcvv:srelinv@,<<.<>1 -1
  d vvvvvvvvvcvv<a1 -1 (((m',Pr1((b,c)))@f)&((n',Pr2((b,c)))@f))&((m',n')@r)
  d vvvv<a1 -1 biject(f,x,y)
  d vvvvcvvvvvcvvc<<::::soneval:::sbiject,<<.<>1,.&2,<<.<>1,.Ve,.Ve,.Ve -9 -5 -1
  d vvvvvvvvv<a1 -59 (((m,Pr1((a,b)))@f)&((n,Pr2((a,b)))@f))&((m,n)@r)
  d vvvv<a1 -1 biject(f,x,y)
  d vvvvcvvvvvcvvc:#:.&2,<<a8 -3 -1 0
  d vvv<a1 -1 WellOrder(x,r)
  d vvvcvcvvvvvcvvc:#::.&2,.&,mp -18 -15 -1
  d vvvcvcvvvvvcvvc:.&,.& -65 -59 -1
  d vvvcvcvvvvvcvvc::.Ei,.Ecn,.Ei -1 n m n'
  d vvvcvcvvv<a1 -1 ((a@y)&(b@y))&(c@y)
  d vvvcvcvvvcvvcvvc:#:.&,<<.<>2 -83 -75 -1
  d vvvcvcvvvc<a1 -1 ((a,b)@{ρ@yXy|(Em:(En:((((m,Pr1(ρ))@f)&((n,Pr2(ρ))@f))&((m,n)@r))))})&((b,c)@{ρ@yXy|(Em:(En:((((m,Pr1(ρ))@f)&((n,Pr2(ρ))@f))&((m,n)@r))))})
  d vvvvvvvvd{@|} x y r f a b c ρ ρ yXy (Em:(En:((((m,Pr1(ρ))@f)&((n,Pr2(ρ))@f))&((m,n)@r))))
  d vvvvvvv<a4 -1 (a,b)
  d vvvvvvv<a1 -1 ((a,b)@{ρ@yXy|(Em:(En:((((m,Pr1(ρ))@f)&((n,Pr2(ρ))@f))&((m,n)@r))))})&((b,c)@{ρ@yXy|(Em:(En:((((m,Pr1(ρ))@f)&((n,Pr2(ρ))@f))&((m,n)@r))))})
  d vvvvvvv.i x y r f a b c ((a,b)@{ρ@yXy|(Em:(En:((((m,Pr1(ρ))@f)&((n,Pr2(ρ))@f))&((m,n)@r))))})&((b,c)@{ρ@yXy|(Em:(En:((((m,Pr1(ρ))@f)&((n,Pr2(ρ))@f))&((m,n)@r))))})
  d vvvvvvvc:#:.&1,<<.<>1 -2 -1
  d vvvvvvvc.&2 -1
  d vvvvvvv<a1 -1 ((a@y)&(b@y))&(c@y)
  d vvvv<a1 -1 biject(f,x,y)
  d vvv<a1 -1 WellOrder(x,r)
  d vvvcvcvvvcc:sEmp2,:.Ee,.Ee -10 -1
  d vvvvvvv<a4 -10 (b,c)
  d vvvvvvv<a1 -1 ((a,b)@{ρ@yXy|(Em:(En:((((m,Pr1(ρ))@f)&((n,Pr2(ρ))@f))&((m,n)@r))))})&((b,c)@{ρ@yXy|(Em:(En:((((m,Pr1(ρ))@f)&((n,Pr2(ρ))@f))&((m,n)@r))))})
  d vvvvvvvc:#:.&2,<<.<>1 -1 -9
  d vvvvvvvc.&2 -1
  d vvvvvvvc.Ecn -1 m'
  d vvvvvvvce.Ecn -1 n'
  d vvvvvvv<a1 -1 ((a@y)&(b@y))&(c@y)
  d vvvv<a1 -1 biject(f,x,y)
  d vvv<a1 -1 WellOrder(x,r)
  d vvvcvcvvvcc:sEmp2,:.Ee,.Ee -10 -1
  d vvvcvc:sOrder:.&,<<.<>2 -112 -1
  d vvvvvvv.i x y r f s m' u (u@s)&((m',u)@f)
  d vvvvvv<a1 -1 (m'@{a@x|(Ev:((v@s)&((a,v)@f)))})&(Vn:((n@{a@x|(Ev:((v@s)&((a,v)@f)))})>((m',n)@r)))
  d vvvvv<a1 -1 (s<y)&~(s={})
  d vvvv<a1 -1 biject(f,x,y)
  d vvvvvvvv:vd{@|},<a4 x y r f s m' u n' ρ ρ (u,n') yXy (Em:(En:((((m,Pr1(ρ))@f)&((n,Pr2(ρ))@f))&((m,n)@r))))
  d vvvvvvvv<a1 -1 n'@s
  d vvvvvvv<a1 -1 (u@s)&((m',u)@f)
  d vvvvvv<a1 -1 (m'@{a@x|(Ev:((v@s)&((a,v)@f)))})&(Vn:((n@{a@x|(Ev:((v@s)&((a,v)@f)))})>((m',n)@r)))
  d vvvvv<a1 -1 (s<y)&~(s={})
  d vvvv<a1 -1 biject(f,x,y)
  d vvvvv.i x y r f s (s<y)&~(s={})
  d vvvvvc<a6 -1 m'
  d vvvvvcv<a6 -1 u
  d vvvvvcvv<a6 -1 n'
  d vvvvvcvvv:d<:.&1,<<.<>1 -1 S
  d vvvvvcvvv<a4 -1 u
  d vvvvvcvv<a1 -1 (u@s)&((m',u)@f)
  d vvvvvvvc<a6 -17 n'
  d vvvvv<a1 -1 (s<y)&~(s={})
  d vvvvvcvvcv:#:.&1,mp -3 -1
  d vvvvvcvvcv<a1 -1 n'@s
  d vvvvvcv<a1 -1 (m'@{a@x|(Ev:((v@s)&((a,v)@f)))})&(Vn:((n@{a@x|(Ev:((v@s)&((a,v)@f)))})>((m',n)@r)))
  d vvvv<a1 -1 biject(f,x,y)
  d vvvvvcvvv<a4 -9 n'
  d vvvvvcvvv<a1 -1 n'@s
  d vvvvvvvv.i x y r f s m' u n' n'@s
  d vvvvv<a1 -1 (s<y)&~(s={})
  d vvvvvcvvvcmp -3 -1
  d vvvvvcvv<a1 -1 (u@s)&((m',u)@f)
  d vvvvvcv<a1 -1 (m'@{a@x|(Ev:((v@s)&((a,v)@f)))})&(Vn:((n@{a@x|(Ev:((v@s)&((a,v)@f)))})>((m',n)@r)))
  d vvvv<a1 -1 biject(f,x,y)
  d vvvvvvvcv<a6 -14 b
  d vvvvvvvcvv:::a7:sPr1,s=r():a7,.=r@:.&2,<<.<>1 -1 n'
  d vvvvvvvcvv<a1 -1 (b,n')@torel(f)
  d vvvvvvvcv<a1 -1 n'@s
  d vvvvvv<a1 -1 (m'@{a@x|(Ev:((v@s)&((a,v)@f)))})&(Vn:((n@{a@x|(Ev:((v@s)&((a,v)@f)))})>((m',n)@r)))
  d vvvv<a1 -1 biject(f,x,y)
  d vvvvvvvvv:v::a7:storel,.=r@:d{@|},.<>t,<a4 x y r f s m' u n' b S S (b,n') f
  d vvvvvvvvv<a1 -1 (b,n')@torel(f)
  d vvvvvvvvv.i x y r f s m' u n' b (b,n')@torel(f)
  d vvvvvvvvvc:<<.<>1,.&1 -2 -1
  d vvvvvvvvvc:::a7:sPr2,s=r():a7,.=r@,<<.<>1 -1 u
  d vvvvvvvv<a1 -1 n'@s
  d vvvvvvv<a1 -1 (u@s)&((m',u)@f)
  d vvvvvv<a1 -1 (m'@{a@x|(Ev:((v@s)&((a,v)@f)))})&(Vn:((n@{a@x|(Ev:((v@s)&((a,v)@f)))})>((m',n)@r)))
  d vvvv<a1 -1 biject(f,x,y)
  d vvvvvv.i x y r f s m' (m'@{a@x|(Ev:((v@s)&((a,v)@f)))})&(Vn:((n@{a@x|(Ev:((v@s)&((a,v)@f)))})>((m',n)@r)))
  d vvvvvvc<a6 -1 u
  d vvvvvvcv<a6 -1 n'
  d vvvvvvcvv<a6 -1 b
  d vvvvvvcvvv:.&2,<a4 -1 b
  d vvvvvvcvvv<a1 -1 (b,n')@torel(f)
  d vvvvvvcvv<a1 -1 n'@s
  d vvvv<a1 -1 biject(f,x,y)
  d vvvvvvvvv:vd{@|},<a4 x y r f s m' u n' b a a b x (Ev:((v@s)&((a,v)@f)))
  d vvvvvvvvv<a1 -1 (b,n')@torel(f)
  d vvvvvvvv<a1 -1 n'@s
  d vvvv<a1 -1 biject(f,x,y)
  d vvvvc<a6 -379 s
  d vvvvcv<a6 -1 m'
  d vvvvcvv<a6 -1 u
  d vvvvcvvv<a6 -1 n'
  d vvvvcvvvv<a6 -1 b
  d vvvvcvvvvv<a1 -1 (b,n')@torel(f)
  d vvvvvvvvvc::sPr1:a7,.=r@:<storel_Pr1,<<.<>2 -25
  d vvvv<a1 -1 biject(f,x,y)
  d vvvvcvvvvvc::a7:::sfuncon::::sbiject,<<.<>1,.&1,.&1,<<.<>1,.&2,.=r@,<<.<>1 -3 -1
  d vvvvcvvvv<a1 -1 n'@s
  d vvvvvvvvc<a6 -43 b
  d vvvvvvvvcv<a1 -1 (b,n')@torel(f)
  d vvvvvvvv<a1 -30 n'@s
  d vvvvvvvvcvc:.&,<.Eirp -2 -1 v n'
  d vvvv<a1 -1 biject(f,x,y)
  d vvvvcvvvvcvc:#:.&,<<.<>2 -16 -6 -1
  d vvvvcvv<a1 -1 (m'@{a@x|(Ev:((v@s)&((a,v)@f)))})&(Vn:((n@{a@x|(Ev:((v@s)&((a,v)@f)))})>((m',n)@r)))
  d vvvvcvvcvvcvcmp -22 -1
  d vvvvcvvcv<a1 -1 (u@s)&((m',u)@f)
  d vvvvcvvcvcvcvc:.&,.& -41 -32 -1
  d vvvvcvvcvcvcvc<.Eirp -1 n b
  d vvvvcvvcvcvcvc<.Eirp -1 m m'
  d vvvvcv<a1 -1 (s<y)&~(s={})
  d vvvvcvvvv<a1 -20 n'@s
  d vvvvcv<a1 -1 (s<y)&~(s={})
  d vvvvvcvvv<a1 -70 n'@s
  d vvvvvcvvvc<::d<:.&1,<<.<>1,.Ve -1 -58
  d vvvv<a1 -1 biject(f,x,y)
  d vvvvcvcvvvc::a7::::sbiject,<<.<>1,.&1,.&2,.=r@,<<.<>2 -4 -1
  d vvvvcvcvvvc:srange<>,<<.<>1 -1 b
  d vvvvcvcvv<a1 -1 (u@s)&((m',u)@f)
  d vvvvcvcv<a1 -1 (m'@{a@x|(Ev:((v@s)&((a,v)@f)))})&(Vn:((n@{a@x|(Ev:((v@s)&((a,v)@f)))})>((m',n)@r)))
  d vvvvcvcvcvcvc:.Emp,.Ee -10 -1
  d vvvvcvcvcvcvc:#::sXi,.&,<<.<>2 -82 -69 -61 -1
  d vvvvcvcvcvcu<a4 -1 n n
  d vvvvcvcvcvc:.&1,.& -90 -1
  d vvvvvv:vd{@|},<a4 x y r f s m' a a m' x (Ev:((v@s)&((a,v)@f)))
  d vvvvvv<a1 -1 (m'@{a@x|(Ev:((v@s)&((a,v)@f)))})&(Vn:((n@{a@x|(Ev:((v@s)&((a,v)@f)))})>((m',n)@r)))
  d vvvvvvc:#:.&1,<<.<>1 -1 -50
  d vvvvvvc:.&2,.Ecn -1 u
  d vvvvv<a1 -1 (s<y)&~(s={})
  d vvvv<a1 -1 biject(f,x,y)
  d vvvvcvcvc:.Emp,.Ecn -7 -1 m
  d vvv<a1 -1 WellOrder(x,r)
  d vvvcv<a6 -334 s
  d vvvcvv::sWellOrder,<<.<>1,.&2 -1
  d vvvcvv<a4 -1 {a@x|(Ev:((v@s)&((a,v)@f)))}
  d vvvcvv<a1 -1 (s<y)&~(s={})
  d vvvcv<a1 -1 biject(f,x,y)
  d vvvvv:d<:v>::d{@|},<<.<>1,.&1,<<.<>2 x y r f s a x (Ev:((v@s)&((a,v)@f)))
  d vvvvv<a1 -1 (s<y)&~(s={})
  d vvvv<a1 -1 biject(f,x,y)
  d vvv<a1 -1 WellOrder(x,r)
  d vvvvcv<a6 -53 a
  d vvvvcvv<a1 -1 (a,choice(s))@torel(f)
  d vvvvvv.i x y r f s a (a,choice(s))@torel(f)
  d vvvvvvc::sPr1:a7,.=r@:<storel_Pr1,<<.<>2 -1
  d vvvv<a1 -1 biject(f,x,y)
  d vvvvcvvc::a7:::sfuncon::::sbiject,<<.<>1,.&1,.&1,<<.<>1,.&2,.=r@,<<.<>1 -4 -1
  d vvvvcv<a1 -1 (s<y)&~(s={})
  d vvvvvc<a6 -108 a
  d vvvvvcv:.&2,<:schoice,.&2 -1
  d vvvvvcv<a1 -1 (a,choice(s))@torel(f)
  d vvvvvv:v>::::a7:storel,.=r@:d{@|},.<>t,<<.<>1,.&1,<a4 x y r f s a S S (a,choice(s)) f
  d vvvvvv<a1 -1 (a,choice(s))@torel(f)
  d vvvvvvcmp -1 -10
  d vvvvv<a1 -1 (s<y)&~(s={})
  d vvvvvcvc:.&,<.Eirp -5 -1 v choice(s)
  d vvvv<a1 -1 biject(f,x,y)
  d vvvvcvcvc:d{@|}:.&,<<.<>2 -10 -1
  d vvvvcv<a1 -70 (s<y)&~(s={})
  d vvvvvc:d<:.&1,<<.<>1 -119 S
  d vvvvvc<a4 -1 choice(s)
  d vvvvvc:.&2,<:schoice,.&2 -121
  d vvvvvcmp -2 -1
  d vvvv<a1 -1 biject(f,x,y)
  d vvvvcvc::a7::::sbiject,<<.<>1,.&1,.&2,.=r@,<<.<>2 -6 -1
  d vvvvcvc:srange<>,<<.<>1 -1 a
  d vvvvcvc:.Emp,es=n{} -9 -1
  d vvvvcvc.Ee -1
  d vvv<a1 -1 WellOrder(x,r)
  d vvvcvcvc:#:.&,mp -33 -29 -1
  d vvvcvcvc.Ecn -1 m'
  d vvvcvcvc:.Emp,.Ee -40 -1
  d vvvcvc:sWellOrder:.&,<<.<>2 -143 -1
  d vvvcvc<.Eirp -1 g {ρ@yXy|(Em:(En:((((m,Pr1(ρ))@f)&((n,Pr2(ρ))@f))&((m,n)@r))))}
  d vvvc<a1 -1 Equiv(x,y)
  d vvv.i x y r Equiv(x,y)
  d vvvc<sEquiv_biject -1 f
  d vvv<a1 -1 WellOrder(x,r)
  d vvvcc:.Emp,.Ee -4 -1
  d u<a4 -1 #x #x
  d vu<a4 -1 #y #y
  d vvu<a4 -1 #r #r
  d vvvcc.Ecn -1 #g
  d vvvcc.Ecn -1 $f
  d vv<a4 -1 $r
  d v<a4 -1 #nf($y,$f)
  d <a4 -1 #nf($x,$f)
  m sEquiv_Well
  ```
  </details>

<a id="sWell_all"></a>
- 134. sWell_all:(∀x:(∃r:WellOrder(x,r)))
  <details>
  <summary><b>证明过程</b></summary>

  ```
  d vsordEquiv A
  d v::v::sord_Well:sEquiv_Well,.t,.&m2,.Emp,.Ee -1 r
  d u<a4 -1 x x
  m sWell_all
  ```
  </details>

---

> 第 5/6 篇。正文中的 `$` 已转义为 `\$`, 不会触发公式渲染; 代码块内为原文。
> 命令可直接粘贴进游戏命令框；编号是相对编号，从空定理表开始逐行执行即可复现。


- [第一章 命题逻辑](https://hedgedoc.envs.net/IU_LnfotQT2iZjdZId9YFw)
- [第二章 一阶逻辑](https://hedgedoc.envs.net/L8W6ggVbSAOvS451Gs6PHw)
- [第三章 皮亚诺算术](https://hedgedoc.envs.net/oFtjqCXESCirxALGiuvRbw)
- [第四章 ZFC](https://hedgedoc.envs.net/ljOPRep8Qi6hXUek3BvMSg)
- [第五章 数系](https://hedgedoc.envs.net/zvcyamTRRwaRHnGHfEh2kQ)
- [第六章 类型论Σ依赖和前后](https://hedgedoc.envs.net/VlrYi5xMRxqt1FsZgqX_5A)
- [第七章 类型论W良基树前后](https://hedgedoc.envs.net/swx1zhnqS1ShQBuEbePFNQ)
- [第八章 同伦类型论(第1部分)](https://hedgedoc.envs.net/sCGKhuBrSzyRVRMCHG_X1g)
- [第八章 同伦类型论(第2部分)](https://hedgedoc.envs.net/H0kQsIfGQYSLwB-WUnLYxQ)
- [附录](https://hedgedoc.envs.net/h0sDOLJdRUy0TUkqEKNT3g)

# Deductrium 攻略 · 良序定理（第 6/6 篇：游戏自带的公理与定义）

> 这些是游戏自带的, 不需要证明, 列在这里备查。

## 公理与定义

<a id="a4"></a>
- a4:(∀\$0:\$1)→#rp(\$1,\$0,\$2)
  来源: 一阶逻辑

<a id="a1"></a>
- a1:\$0→(\$1→\$0)
  来源: 命题逻辑

<a id="a8"></a>
- a8:(\$0=\$1)→(\$2→#rp(\$2,\$0,\$1,\$3))
  来源: 一阶逻辑

<a id="a6"></a>
- a6:#nf(\$1,\$0)→(∀\$0:#nf(\$1,\$0))
  来源: 一阶逻辑

<a id="a7"></a>
- a7:\$0=\$0
  来源: 一阶逻辑

<a id="d{@|}"></a>
- d{@|}:(\$x∈{\$x∈#nf(\$y,\$x)|\$z})↔((\$x∈#nf(\$y,\$x))∧\$z)
  来源: 集合符号定义

<a id="mp"></a>
- mp:\$1
  来源: 命题逻辑

<a id="d\"></a>
- d\:(#nf(\$a,\$c)\#nf(\$b,\$c))={\$c∈#nf(\$a,\$c)|¬(\$c∈#nf(\$b,\$c))}
  来源: 集合符号定义

<a id="d&lt;"></a>
- d<:(#nf(\$a,\$0)<#nf(\$b,\$0))↔(∀\$0:((\$0∈#nf(\$a,\$0))→(\$0∈#nf(\$b,\$0))))
  来源: 集合符号定义

<a id="dS"></a>
- dS:S(\$x)=(\$xU{\$x})
  来源: 集合算数连接

<a id="dU"></a>
- dU:(\$z∈(\$xU\$y))↔((\$z∈\$x)|(\$z∈\$y))
  来源: 集合符号定义

<a id="d{.}"></a>
- d{.}:(\$1∈{\$2})↔(\$1=\$2)
  来源: 集合符号定义

<a id="a3"></a>
- a3:(¬\$0→¬\$1)→(\$1→\$0)
  来源: 命题逻辑

<a id="d{}"></a>
- d{}:(∀x:¬(x∈{}))
  来源: 集合符号定义

<a id="d&"></a>
- d&:(\$0∧\$1)↔¬(\$0→¬\$1)
  来源: 逻辑符号定义

<a id="d|"></a>
- d|:(\$0|\$1)↔(¬\$0→\$1)
  来源: 逻辑符号定义

<a id="a2"></a>
- a2:(\$0→(\$1→\$2))→((\$0→\$1)→(\$0→\$2))
  来源: 命题逻辑

<a id="dE"></a>
- dE:(∃\$0:\$1)↔¬(∀\$0:¬\$1)
  来源: 逻辑符号定义

<a id="a5"></a>
- a5:(∀\$0:(\$1→\$2))→((∀\$0:\$1)→(∀\$0:\$2))
  来源: 一阶逻辑

<a id="dE!"></a>
- dE!:(∃!#nf(\$0,\$2):#nf(\$1,\$2))↔((∃#nf(\$0,\$2):#nf(\$1,\$2))∧(∀#nf(\$0,\$2):(∀\$2:((#nf(\$1,\$2)∧#rp(#nf(\$1,\$2),#nf(\$0,\$2),\$2))→(#nf(\$0,\$2)=\$2)))))
  来源: 逻辑符号定义

<a id="d&lt;&gt;1"></a>
- d<>1:(\$0↔\$1)→¬((\$0→\$1)→¬(\$1→\$0))
  来源: 逻辑符号定义

<a id="d{|@}"></a>
- d{|@}:(#nf(\$w,\$x)∈{\$z|\$x∈#nf(\$y,\$x)})↔(∃\$x:((\$x∈#nf(\$y,\$x))∧(\$z=#nf(\$w,\$x))))
  来源: 集合符号定义

<a id="dI"></a>
- dI:(\$z∈(\$xI\$y))↔((\$z∈\$x)∧(\$z∈\$y))
  来源: 集合符号定义

<a id="d()pr"></a>
- d()pr:(∃\$x:(∃\$y:(\$0=(\$x,\$y))))→(\$0=(Pr1(\$0),Pr2(\$0)))
  来源: 集合符号定义

<a id="d&lt;&gt;2"></a>
- d<>2:¬((\$0→\$1)→¬(\$1→\$0))→(\$0↔\$1)
  来源: 逻辑符号定义

<a id="dX"></a>
- dX:(#nf(\$a,\$m,\$n)X#nf(\$b,\$m,\$n))=Union({{(#nf(\$m,\$n),#nf(\$n,\$m))|#nf(\$n,\$m)∈#nf(\$b,\$m,\$n)}|#nf(\$m,\$n)∈#nf(\$a,\$m,\$n)})
  来源: 集合符号定义

<a id="dUnion"></a>
- dUnion:(#nf(\$z,\$0)∈Union(#nf(\$x,\$0)))↔(∃\$0:((\$0∈#nf(\$x,\$0))∧(#nf(\$z,\$0)∈\$0)))
  来源: 集合符号定义

<a id="aExt"></a>
- aExt:(∀x:(∀y:((∀z:¬(((z∈x)→(z∈y))→¬((z∈y)→(z∈x))))→(x=y))))
  来源: ZFC集合论

<a id="dOrder"></a>
- dOrder:(∀x:(∀r:(Order(x,r)↔((∀a:(∀b:(((a∈x)∧(b∈x))→((Rel(a,r,b)|Rel(b,r,a))∧((Rel(a,r,b)∧Rel(b,r,a))↔(a=b))))))∧(∀a:(∀b:(∀c:((((a∈x)∧(b∈x))∧(c∈x))→((Rel(a,r,b)∧Rel(b,r,c))→Rel(a,r,c))))))))))
  来源: 集合符号定义

<a id="dWOrder"></a>
- dWOrder:(∀x:(∀r:(WellOrder(x,r)↔(Order(x,r)∧(∀s:(((s<x)∧¬(s={}))→(∃m:((m∈s)∧(∀n:((n∈s)→Rel(m,r,n)))))))))))
  来源: 集合符号定义

<a id="d()"></a>
- d():(\$1,\$2)={{\$1},{\$1,\$2}}
  来源: 集合符号定义

<a id="d{..}"></a>
- d{..}:(\$1∈{\$2,\$3})↔((\$1=\$2)|(\$1=\$3))
  来源: 集合符号定义

<a id="dRel"></a>
- dRel:(∀a:(∀b:(∀r:(Rel(a,r,b)↔(∃f:((f∈r)∧(f=(a,b))))))))
  来源: 集合符号定义

<a id="dEquiv"></a>
- dEquiv:(∀a:(∀b:(Equiv(a,b)↔(∃r:((∀x:((x∈a)→(∃!y:((y∈b)∧Rel(x,r,y)))))∧(∀y:((y∈b)→(∃!x:((x∈a)∧Rel(x,r,y))))))))))
  来源: 集合符号定义

<a id="aReg"></a>
- aReg:(∀x:(¬(∀a:¬(a∈x))→¬(∀y:((y∈x)→¬(∀z:((z∈y)→¬(z∈x)))))))
  来源: ZFC集合论

<a id="aRepl"></a>
- aRepl:(∀#nf(\$x,\$y,\$z):¬(∀#nf(\$y,\$x,\$z):¬(∀#nf(\$z,\$x,\$y):(#nf(\$0,\$y)→(#nf(\$z,\$x,\$y)=#nf(\$y,\$x,\$z))))))→(∀#nf(\$y,\$x,\$z):¬(∀#nf(\$x,\$y,\$z):¬(∀#nf(\$z,\$x,\$y):¬(((#nf(\$z,\$x,\$y)∈#nf(\$x,\$y,\$z))→¬(∀#nf(\$x,\$y,\$z):((#nf(\$x,\$y,\$z)∈#nf(\$y,\$x,\$z))→¬#nf(\$0,\$y))))→¬(¬(∀#nf(\$x,\$y,\$z):((#nf(\$x,\$y,\$z)∈#nf(\$y,\$x,\$z))→¬#nf(\$0,\$y)))→(#nf(\$z,\$x,\$y)∈#nf(\$x,\$y,\$z)))))))
  来源: ZFC集合论

<a id="aSep"></a>
- aSep:(∀#nf(\$x,\$y,\$z):¬(∀#nf(\$y,\$x,\$z):¬(∀#nf(\$z,\$x,\$y):¬(((#nf(\$z,\$x,\$y)∈#nf(\$y,\$x,\$z))→¬((#nf(\$z,\$x,\$y)∈#nf(\$x,\$y,\$z))→¬#nf(\$0,\$y)))→¬(¬((#nf(\$z,\$x,\$y)∈#nf(\$x,\$y,\$z))→¬#nf(\$0,\$y))→(#nf(\$z,\$x,\$y)∈#nf(\$y,\$x,\$z)))))))
  来源: ZFC集合论

<a id="apn4"></a>
- apn4:(∀x:(∀y:((S(x)=S(y))→(x=y))))
  来源: 皮亚诺公理

---

> 第 6/6 篇。正文中的 `$` 已转义为 `\$`, 不会触发公式渲染; 代码块内为原文。
> 命令可直接粘贴进游戏命令框；编号是相对编号，从空定理表开始逐行执行即可复现。
