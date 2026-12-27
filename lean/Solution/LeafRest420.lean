import Solution.LeafCertified
namespace Erdos272.Cross.Solver
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

private theorem LeafMid420p136 : Certified 3 420 459 0 62 3 33 :=
  leafCert (.time 19 21
(.side
(.time 28 29
(.leaf 493990978726481363870) (.leaf 505520233354968433566)) (.leaf 2213027670699024011595722522125538149532382)) (.side
(.time 30 31
(.leaf 517049448401036903326) (.leaf 528578663447105373086)) (.leaf 8857414352850816039672860704436126622))) (by decide +kernel)

private theorem LeafMid420p137 : Certified 3 420 439 63 124 19 33 :=
  leafCert (.side
(.time 28 29
(.leaf 28943051558388093888373653504926) (.leaf 113478514393700823977165726)) (.time 28 29
(.leaf 26486988446866983799323379106708) (.leaf 104062115446714079128847252))) (by decide +kernel)

private theorem LeafMid420p138 : Certified 3 440 459 63 124 21 33 :=
  leafCert (.side
(.time 30 31
(.leaf 116500835860266424555013022) (.leaf 455944608656874013598)) (.time 30 31
(.leaf 107084429995750652065612692) (.leaf 110106744544787225002378132))) (by decide +kernel)

private theorem LeafMid420p139 : Certified 3 420 459 63 124 3 33 :=
  timeCert 19 21 (by decide +kernel) LeafMid420p137 LeafMid420p138

private theorem LeafMid420p140 : Certified 3 420 459 0 124 3 33 :=
  sideCert LeafMid420p136 LeafMid420p139

private theorem LeafMid420p141 : Certified 3 420 459 0 62 34 64 :=
  leafCert (.time 19 21
(.size
(.side
(.leaf 132519096052631233478787998) (.leaf 468626745207549330334)) (.side
(.leaf 28062) (.leaf 26014))) (.size
(.side
(.leaf 138563725150704379352318878) (.leaf 491685175299686269854)) (.side
(.leaf 29342) (.leaf 27294)))) (by decide +kernel)

private theorem LeafMid420p142 : Certified 3 420 439 63 124 34 64 :=
  leafCert (.size
(.side
(.time 28 29
(.leaf 110408975999690882296054676) (.leaf 113478514393700823977165726)) (.time 28 29
(.leaf 101039800897677506192081812) (.leaf 104062115446714079128847252))) (.side
(.leaf 24020) (.leaf 22036))) (by decide +kernel)

private theorem LeafMid420p143 : Certified 3 440 459 63 124 34 64 :=
  leafCert (.size
(.side
(.leaf 2153137974120938842026168591217546944316126) (.leaf 1983507210965653101957792382805132549554900)) (.side
(.leaf 25310) (.leaf 23316))) (by decide +kernel)

private theorem LeafMid420p144 : Certified 3 420 459 63 124 34 64 :=
  timeCert 19 21 (by decide +kernel) LeafMid420p142 LeafMid420p143

private theorem LeafMid420p145 : Certified 3 420 459 0 124 34 64 :=
  sideCert LeafMid420p141 LeafMid420p144

private theorem LeafMid420p146 : Certified 3 420 459 0 124 3 64 :=
  sizeCert LeafMid420p140 LeafMid420p145

private theorem LeafMid420p147 : Certified 3 460 499 0 62 4 34 :=
  leafCert (.time 23 24
(.side
(.leaf 682893873917740885891836764016046678240214385374) (.leaf 35372913029134182511685406294942)) (.side
(.leaf 711438795104752859102909990921074267518121018078) (.leaf 36957479906200386871957629961118))) (by decide +kernel)

private theorem LeafMid420p148 : Certified 3 460 479 63 124 23 34 :=
  leafCert (.side
(.leaf 592977236610158188975072255456766171198353048286) (.time 31 33
(.leaf 113129059093823797939143572) (.leaf 443082327433906488212))) (by decide +kernel)

private theorem LeafMid420p149 : Certified 3 480 499 63 124 24 34 :=
  leafCert (.side
(.leaf 9044337039758069834299958572288050078) (.time 33 34
(.leaf 454611502897556358036) (.leaf 466140757526043427732))) (by decide +kernel)

private theorem LeafMid420p150 : Certified 3 460 499 63 124 4 34 :=
  timeCert 23 24 (by decide +kernel) LeafMid420p148 LeafMid420p149

private theorem LeafMid420p151 : Certified 3 460 499 0 124 4 34 :=
  sideCert LeafMid420p147 LeafMid420p150

private theorem LeafMid420p152 : Certified 3 460 499 0 62 35 64 :=
  leafCert (.time 23 24
(.size
(.side
(.leaf 144608354248777525225849758) (.leaf 7490503966)) (.side
(.leaf 30622) (.leaf 28574))) (.size
(.side
(.leaf 150652983346850671099380638) (.leaf 7826048286)) (.side
(.leaf 31902) (.leaf 29854)))) (by decide +kernel)

private theorem LeafMid420p153 : Certified 3 460 499 63 124 35 64 :=
  leafCert (.time 23 24
(.size
(.side
(.leaf 125567772589847115724227486) (.leaf 2092397568380353410266072257183298377220820)) (.side
(.leaf 26590) (.leaf 24596))) (.size
(.side
(.leaf 131612401687920261597758366) (.leaf 2201287925795053718574352131561464204886740)) (.side
(.leaf 27870) (.leaf 6783239636)))) (by decide +kernel)

private theorem LeafMid420p154 : Certified 3 460 499 0 124 35 64 :=
  sideCert LeafMid420p152 LeafMid420p153

private theorem LeafMid420p155 : Certified 3 460 499 0 124 4 64 :=
  sizeCert LeafMid420p151 LeafMid420p154

private theorem LeafMid420p156 : Certified 3 420 499 0 124 3 64 :=
  timeCert 3 4 (by decide +kernel) LeafMid420p146 LeafMid420p155

private theorem LeafMid420p157 : Certified 3 420 459 125 186 3 33 :=
  leafCert (.time 19 21
(.side
(.time 28 29
(.leaf 91632853637214462733714316) (.leaf 94655168186251035670479756)) (.leaf 5860162630295011055080644413047178122)) (.side
(.time 30 31
(.leaf 97691649888779619230548879) (.leaf 384193218780392588175)) (.leaf 6275544715185477767988519169260258186))) (by decide +kernel)

private theorem LeafMid420p158 : Certified 3 420 459 187 248 3 33 :=
  leafCert (.leaf 26594963218468078544458189899877170178511781765255776436938) (by decide +kernel)

private theorem LeafMid420p159 : Certified 3 420 459 125 248 3 33 :=
  sideCert LeafMid420p157 LeafMid420p158

private theorem LeafMid420p160 : Certified 3 420 459 125 248 34 64 :=
  leafCert (.side
(.time 19 21
(.leaf 1704986090395667053581136300014552327127754) (.size
(.leaf 1813876447810367361889416174392718154793674) (.leaf 21322))) (.leaf 81952002311302755587195786)) (by decide +kernel)

private theorem LeafMid420p161 : Certified 3 420 459 125 248 3 64 :=
  sizeCert LeafMid420p159 LeafMid420p160

private theorem LeafMid420p162 : Certified 3 460 499 125 186 4 34 :=
  leafCert (.time 23 24
(.side
(.time 31 33
(.leaf 103736272069323737462997903) (.leaf 407251688454948127631)) (.leaf 6690928463868263978270958875597865866)) (.side
(.time 33 34
(.leaf 109780908084925910978921364) (.leaf 430400190883231171476)) (.leaf 7106312215026939711893153805482591116))) (by decide +kernel)

private theorem LeafMid420p163 : Certified 3 460 499 187 248 4 34 :=
  leafCert (.leaf 2097191422858093447307482108539060065632145329629698010665960040039114) (by decide +kernel)

private theorem LeafMid420p164 : Certified 3 460 499 125 248 4 34 :=
  sideCert LeafMid420p162 LeafMid420p163

private theorem LeafMid420p165 : Certified 3 460 499 125 248 35 64 :=
  leafCert (.side
(.time 23 24
(.size
(.side
(.leaf 1923192159806317801292967250334012663399119) (.leaf 371421049475989767050)) (.leaf 5924979978)) (.size
(.side
(.leaf 2032082517221018109601247124712178491065039) (.leaf 103410435609462423438230410)) (.leaf 1641158931907466))) (.leaf 24652352194478558148835322364810)) (by decide +kernel)

private theorem LeafMid420p166 : Certified 3 460 499 125 248 4 64 :=
  sizeCert LeafMid420p164 LeafMid420p165

private theorem LeafMid420p167 : Certified 3 420 499 125 248 3 64 :=
  timeCert 3 4 (by decide +kernel) LeafMid420p161 LeafMid420p166

private theorem LeafMid420p168 : Certified 3 420 499 0 248 3 64 :=
  sideCert LeafMid420p156 LeafMid420p167

private theorem LeafMid420p169 : Certified 3 420 459 0 124 65 126 :=
  leafCert (.size
(.side
(.time 19 21
(.leaf 28062) (.leaf 29342)) (.time 19 21
(.leaf 6295389071) (.leaf 455674312483447505615))) (.side
(.leaf 29342) (.leaf 25292))) (by decide +kernel)

private theorem LeafMid420p170 : Certified 3 460 499 0 124 65 126 :=
  leafCert (.size
(.side
(.time 23 24
(.leaf 30622) (.leaf 31902)) (.time 23 24
(.leaf 125520534909789303267656404) (.leaf 131565164007862449141187284))) (.side
(.leaf 31902) (.leaf 27855))) (by decide +kernel)

private theorem LeafMid420p171 : Certified 3 420 499 0 124 65 126 :=
  timeCert 3 4 (by decide +kernel) LeafMid420p169 LeafMid420p170

private theorem LeafMid420p172 : Certified 3 420 499 125 248 65 126 :=
  leafCert (.time 3 4
(.leaf 5589435274) (.size
(.leaf 6260523914) (.leaf 23882))) (by decide +kernel)

private theorem LeafMid420p173 : Certified 3 420 499 0 248 65 126 :=
  sideCert LeafMid420p171 LeafMid420p172

private theorem LeafMid420p174 : Certified 3 420 499 0 248 3 126 :=
  sizeCert LeafMid420p168 LeafMid420p173

private theorem LeafMid420p175 : Certified 3 420 499 249 372 3 64 :=
  leafCert (.time 3 4
(.leaf 298518244308126968466510007607329882118797394826) (.leaf 93220577656188041248499897668515370469761487653569418)) (by decide +kernel)

private theorem LeafMid420p176 : Certified 3 420 499 373 496 3 64 :=
  leafCert (.leaf 12272259881847705333345237067089684360645059657176056857480) (by decide +kernel)

private theorem LeafMid420p177 : Certified 3 420 499 249 496 3 64 :=
  sideCert LeafMid420p175 LeafMid420p176

private theorem LeafMid420p178 : Certified 3 420 499 249 496 65 126 :=
  leafCert (.leaf 15944) (by decide +kernel)

private theorem LeafMid420p179 : Certified 3 420 499 249 496 3 126 :=
  sizeCert LeafMid420p177 LeafMid420p178

private theorem LeafMid420p180 : Certified 3 420 499 0 496 3 126 :=
  sideCert LeafMid420p174 LeafMid420p179

private theorem LeafMid420p181 : Certified 3 420 499 0 496 127 250 :=
  leafCert (.side
(.size
(.side
(.time 3 4
(.leaf 29322) (.leaf 31882)) (.leaf 23880)) (.leaf 0)) (.leaf 15944)) (by decide +kernel)

private theorem LeafMid420p182 : Certified 3 420 499 0 496 3 250 :=
  sizeCert LeafMid420p180 LeafMid420p181

theorem clear3_420_499 : Clear 3 420 499 :=
  checked 3 (by decide +kernel) LeafMid420p182

private theorem LeafMid420p184 : Certified 4 420 459 0 62 3 33 :=
  leafCert (.time 19 21
(.side
(.time 28 29
(.leaf 493991009512806941918) (.leaf 505520242151128564958)) (.leaf 122847705636659245042107614)) (.side
(.time 30 31
(.leaf 1972386882127070) (.leaf 2016367347238110)) (.leaf 128892339346418409343026398))) (by decide +kernel)

private theorem LeafMid420p185 : Certified 4 420 459 63 124 3 33 :=
  leafCert (.time 19 21
(.side
(.time 28 29
(.leaf 421356954722575582430) (.leaf 1651329486816478)) (.time 28 29
(.leaf 385436243407538226388) (.leaf 396965458453606696148))) (.side
(.leaf 147962550603276012471385164790692218557797925498913502) (.leaf 136305607611925657277484318654255542265431789583467220))) (by decide +kernel)

private theorem LeafMid420p186 : Certified 4 420 459 0 124 3 33 :=
  sideCert LeafMid420p184 LeafMid420p185

private theorem LeafMid420p187 : Certified 4 420 459 0 124 34 64 :=
  leafCert (.side
(.time 19 21
(.size
(.side
(.leaf 505520224558875411678) (.leaf 6819415774)) (.side
(.leaf 28062) (.leaf 26014))) (.size
(.side
(.leaf 528578654651012351198) (.leaf 7154960094)) (.side
(.leaf 29342) (.leaf 27294)))) (.time 19 21
(.size
(.side
(.leaf 29747715908474206666918395904734) (.leaf 104062150034403197799367892)) (.side
(.leaf 24030) (.leaf 22036))) (.size
(.side
(.leaf 455944599860780991710) (.leaf 110106779132476343672898772)) (.side
(.leaf 25310) (.leaf 23316))))) (by decide +kernel)

private theorem LeafMid420p188 : Certified 4 420 459 0 124 3 64 :=
  sizeCert LeafMid420p186 LeafMid420p187

private theorem LeafMid420p189 : Certified 4 460 499 0 62 4 34 :=
  leafCert (.time 23 24
(.side
(.leaf 179016560229246120972735157048823311351369362296013534) (.leaf 134936982279549610498720990)) (.side
(.leaf 186499425776417260618579926459755169220085554792104670) (.leaf 537802026687934235870))) (by decide +kernel)

private theorem LeafMid420p190 : Certified 4 460 499 63 124 4 34 :=
  leafCert (.time 23 24
(.side
(.leaf 125567788730792160685196510) (.leaf 143788495995059880218687184997762911326070164203504340)) (.side
(.leaf 131612417828865306558727390) (.leaf 151271384378194103159890051341270280386708538823541460))) (by decide +kernel)

private theorem LeafMid420p191 : Certified 4 460 499 0 124 4 34 :=
  sideCert LeafMid420p189 LeafMid420p190

private theorem LeafMid420p192 : Certified 4 460 499 0 124 35 64 :=
  leafCert (.side
(.time 23 24
(.size
(.side
(.leaf 551637084743149290718) (.leaf 7490504414)) (.side
(.leaf 30622) (.leaf 28574))) (.size
(.side
(.leaf 574695514835286230238) (.leaf 7826048734)) (.side
(.leaf 31902) (.leaf 29854)))) (.time 23 24
(.size
(.side
(.leaf 1827251347260638) (.leaf 116151408230549489546429652)) (.side
(.leaf 26590) (.leaf 24596))) (.size
(.side
(.leaf 1915212411700446) (.leaf 122196018881878561710408916)) (.side
(.leaf 27870) (.leaf 25876))))) (by decide +kernel)

private theorem LeafMid420p193 : Certified 4 460 499 0 124 4 64 :=
  sizeCert LeafMid420p191 LeafMid420p192

private theorem LeafMid420p194 : Certified 4 420 499 0 124 3 64 :=
  timeCert 3 4 (by decide +kernel) LeafMid420p188 LeafMid420p193

private theorem LeafMid420p195 : Certified 4 420 459 125 248 3 33 :=
  leafCert (.side
(.time 19 21
(.side
(.leaf 117177474071034648536800125724890967539370008250155727) (.leaf 85276575985403076914185418)) (.side
(.leaf 124677900473816842313021436286390931996244254060708559) (.leaf 91321200471790204293219530))) (.leaf 1476317191363303458419022530312793068405962)) (by decide +kernel)

private theorem LeafMid420p196 : Certified 4 420 459 125 248 34 64 :=
  leafCert (.side
(.time 19 21
(.leaf 24810810937356420183883199808202) (.leaf 475496811201309637389309748759964415120160326346)) (.leaf 4549249226)) (by decide +kernel)

private theorem LeafMid420p197 : Certified 4 420 459 125 248 3 64 :=
  sizeCert LeafMid420p195 LeafMid420p196

private theorem LeafMid420p198 : Certified 4 460 499 125 248 4 34 :=
  leafCert (.side
(.time 23 24
(.side
(.leaf 132160788856951065254224302629898301056882972279440084) (.leaf 97375260503799968633455820)) (.side
(.leaf 532809857880920629886724885969638549466708443860) (.leaf 103419889601873114506986700))) (.leaf 116417527362150165150299632454795303818898623468929994)) (by decide +kernel)

private theorem LeafMid420p199 : Certified 4 460 499 125 248 35 64 :=
  leafCert (.side
(.time 23 24
(.size
(.leaf 1922766742917743053476230813189328641458890) (.leaf 22602)) (.size
(.side
(.leaf 112826843779865185606436052) (.leaf 1504956996650188)) (.leaf 6260524234))) (.leaf 1368480115328202)) (by decide +kernel)

private theorem LeafMid420p200 : Certified 4 460 499 125 248 4 64 :=
  sizeCert LeafMid420p198 LeafMid420p199

private theorem LeafMid420p201 : Certified 4 420 499 125 248 3 64 :=
  timeCert 3 4 (by decide +kernel) LeafMid420p197 LeafMid420p200

private theorem LeafMid420p202 : Certified 4 420 499 0 248 3 64 :=
  sideCert LeafMid420p194 LeafMid420p201

private theorem LeafMid420p203 : Certified 4 420 499 0 124 65 126 :=
  leafCert (.time 3 4
(.size
(.side
(.time 19 21
(.leaf 7356286174) (.leaf 29342)) (.time 19 21
(.leaf 6295389391) (.leaf 455764384819677496020))) (.side
(.leaf 29342) (.leaf 25295))) (.size
(.side
(.time 23 24
(.leaf 30622) (.leaf 31902)) (.time 23 24
(.leaf 1826564082762964) (.leaf 501881315372762662100))) (.side
(.leaf 31902) (.leaf 27860)))) (by decide +kernel)

private theorem LeafMid420p204 : Certified 4 420 499 125 248 65 126 :=
  leafCert (.time 3 4
(.leaf 21322) (.leaf 1641158931907786)) (by decide +kernel)

private theorem LeafMid420p205 : Certified 4 420 499 0 248 65 126 :=
  sideCert LeafMid420p203 LeafMid420p204

private theorem LeafMid420p206 : Certified 4 420 499 0 248 3 126 :=
  sizeCert LeafMid420p202 LeafMid420p205

private theorem LeafMid420p207 : Certified 4 420 499 249 496 3 126 :=
  leafCert (.size
(.leaf 115387147546991568653182332825567259519558313869238003754579608276404473943818952) (.leaf 15944)) (by decide +kernel)

private theorem LeafMid420p208 : Certified 4 420 499 0 496 3 126 :=
  sideCert LeafMid420p206 LeafMid420p207

private theorem LeafMid420p209 : Certified 4 420 499 0 496 127 250 :=
  leafCert (.leaf 0) (by decide +kernel)

private theorem LeafMid420p210 : Certified 4 420 499 0 496 3 250 :=
  sizeCert LeafMid420p208 LeafMid420p209

theorem clear4_420_499 : Clear 4 420 499 :=
  checked 3 (by decide +kernel) LeafMid420p210
end Erdos272.Cross.Solver
