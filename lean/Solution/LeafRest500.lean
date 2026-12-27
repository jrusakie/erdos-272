import Solution.LeafCertified
namespace Erdos272.Cross.Solver
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

private theorem LeafMid500p130 : Certified 3 500 539 0 72 8 41 :=
  leafCert (.time 26 28
(.side
(.leaf 193982291323588400264425092011499597257568210384323294) (.leaf 9999719661728478117949569896864547742)) (.side
(.leaf 768528702812991254345241429699054072973430883038) (.leaf 39730465594199638687731668222878))) (by decide +kernel)

private theorem LeafMid500p131 : Certified 3 500 519 73 144 26 41 :=
  leafCert (.side
(.time 35 36
(.leaf 131612401687920261597758366) (.leaf 513590644304797762462)) (.time 35 36
(.leaf 120684845466415230281057172) (.leaf 123707160015451803217822612))) (by decide +kernel)

private theorem LeafMid500p132 : Certified 3 520 539 73 144 28 41 :=
  leafCert (.side
(.leaf 174152637108282709470237496201205072705641031461765854) (.time 37 38
(.leaf 126729474564488376154588052) (.leaf 494963795141214602132))) (by decide +kernel)

private theorem LeafMid500p133 : Certified 3 500 539 73 144 8 41 :=
  timeCert 26 28 (by decide +kernel) LeafMid500p131 LeafMid500p132

private theorem LeafMid500p134 : Certified 3 500 539 0 144 8 41 :=
  sideCert LeafMid500p130 LeafMid500p133

private theorem LeafMid500p135 : Certified 3 500 539 0 72 42 74 :=
  leafCert (.time 26 28
(.size
(.side
(.leaf 597753953723516191646) (.leaf 8077706526)) (.side
(.leaf 33182) (.leaf 30814))) (.size
(.side
(.leaf 620812383815653131166) (.leaf 8413251038)) (.leaf 11183561919364773470484758044421391070))) (by decide +kernel)

private theorem LeafMid500p136 : Certified 3 500 539 73 144 42 74 :=
  leafCert (.time 26 28
(.size
(.side
(.leaf 9248783728562878672173346865251091358) (.leaf 32429090661791879769120842974100)) (.side
(.leaf 28510) (.leaf 26196))) (.size
(.side
(.leaf 140679345335029980408054686) (.leaf 8916476717237202087248618982445417364)) (.side
(.leaf 29790) (.leaf 27476)))) (by decide +kernel)

private theorem LeafMid500p137 : Certified 3 500 539 0 144 42 74 :=
  sideCert LeafMid500p135 LeafMid500p136

private theorem LeafMid500p138 : Certified 3 500 539 0 144 8 74 :=
  sizeCert LeafMid500p134 LeafMid500p137

private theorem LeafMid500p139 : Certified 3 540 579 0 72 12 43 :=
  leafCert (.time 30 32
(.side
(.leaf 3040594387050746354738649567399598439793374) (.leaf 41315030657873654861546309288862)) (.side
(.leaf 12014330842839991237819402472601944990) (.leaf 163648935907707934727472030))) (by decide +kernel)

private theorem LeafMid500p140 : Certified 3 540 579 73 144 12 43 :=
  leafCert (.time 30 32
(.side
(.leaf 10082796411465035360006057838132069278) (.leaf 44068475189006153382575755780177813578478221705658428818132)) (.side
(.leaf 10498180160147821570288497544469676958) (.leaf 175590754496408015247281190399050170067372596662371028))) (by decide +kernel)

private theorem LeafMid500p141 : Certified 3 540 579 0 144 12 43 :=
  sideCert LeafMid500p139 LeafMid500p140

private theorem LeafMid500p142 : Certified 3 540 579 0 72 44 74 :=
  leafCert (.time 30 32
(.size
(.side
(.leaf 643870813907790070686) (.leaf 33374)) (.leaf 168786870641070108719973278)) (.size
(.side
(.leaf 666929243999927010206) (.leaf 9084340062)) (.leaf 174831499739143254593504158))) (by decide +kernel)

private theorem LeafMid500p143 : Certified 3 540 579 73 144 44 74 :=
  leafCert (.time 30 32
(.size
(.side
(.leaf 559707544071490241438) (.leaf 35598221695841194356749647217556)) (.side
(.leaf 31070) (.leaf 28756))) (.size
(.side
(.leaf 582765974163627180958) (.leaf 37182781319349022264733002105748)) (.side
(.leaf 32350) (.leaf 30036)))) (by decide +kernel)

private theorem LeafMid500p144 : Certified 3 540 579 0 144 44 74 :=
  sideCert LeafMid500p142 LeafMid500p143

private theorem LeafMid500p145 : Certified 3 540 579 0 144 12 74 :=
  sizeCert LeafMid500p141 LeafMid500p144

private theorem LeafMid500p146 : Certified 3 500 579 0 144 3 74 :=
  timeCert 8 12 (by decide +kernel) LeafMid500p138 LeafMid500p145

private theorem LeafMid500p147 : Certified 3 500 539 145 216 8 41 :=
  leafCert (.time 26 28
(.side
(.leaf 36602156867139312063422840106398250550786564385492140294860) (.leaf 26712288046626889770154989192074)) (.side
(.leaf 38568348663608334019158242701295818490282341798086618907343) (.leaf 28296851296912176522025868198794))) (by decide +kernel)

private theorem LeafMid500p148 : Certified 3 500 539 217 288 8 41 :=
  leafCert (.leaf 8257263121506072560241396674487231998726323368905023254073705162) (by decide +kernel)

private theorem LeafMid500p149 : Certified 3 500 539 145 288 8 41 :=
  sideCert LeafMid500p147 LeafMid500p148

private theorem LeafMid500p150 : Certified 3 500 539 145 288 42 74 :=
  leafCert (.side
(.time 26 28
(.leaf 2031657224947330280923907465515005760766666) (.leaf 2140547520054468286814255797527215637791434)) (.leaf 5388109066)) (by decide +kernel)

private theorem LeafMid500p151 : Certified 3 500 539 145 288 8 74 :=
  sizeCert LeafMid500p149 LeafMid500p150

private theorem LeafMid500p152 : Certified 3 540 579 145 216 12 43 :=
  leafCert (.time 30 32
(.side
(.leaf 40529942955916671757856926896048214245314327874481629692623) (.leaf 7833233772745926056547668068026286986)) (.side
(.leaf 42491537248225009496555611090800610000349862787726607123156) (.leaf 8249266561011918643623429309952164748))) (by decide +kernel)

private theorem LeafMid500p153 : Certified 3 540 579 217 288 12 43 :=
  leafCert (.leaf 9285700821676164416278151691920491977892340221067257563222377162) (by decide +kernel)

private theorem LeafMid500p154 : Certified 3 540 579 145 288 12 43 :=
  sideCert LeafMid500p152 LeafMid500p153

private theorem LeafMid500p155 : Certified 3 540 579 145 288 44 74 :=
  leafCert (.side
(.time 30 32
(.size
(.leaf 2249437877469168595122535671905381465457354) (.leaf 26442)) (.size
(.side
(.leaf 34324376838325874483307029988239) (.leaf 1746712148837642)) (.leaf 7267157450))) (.leaf 416384988155656799114)) (by decide +kernel)

private theorem LeafMid500p156 : Certified 3 540 579 145 288 12 74 :=
  sizeCert LeafMid500p154 LeafMid500p155

private theorem LeafMid500p157 : Certified 3 500 579 145 288 3 74 :=
  timeCert 8 12 (by decide +kernel) LeafMid500p151 LeafMid500p156

private theorem LeafMid500p158 : Certified 3 500 579 0 288 3 74 :=
  sideCert LeafMid500p146 LeafMid500p157

private theorem LeafMid500p159 : Certified 3 500 539 0 144 75 146 :=
  leafCert (.size
(.side
(.time 26 28
(.leaf 33182) (.leaf 34462)) (.time 26 28
(.leaf 7469794191) (.leaf 2046122810934164))) (.side
(.leaf 34462) (.leaf 29772))) (by decide +kernel)

private theorem LeafMid500p160 : Certified 3 540 579 0 144 75 146 :=
  leafCert (.size
(.side
(.time 30 32
(.leaf 35742) (.leaf 37022)) (.time 30 32
(.leaf 2134427338539924) (.leaf 2222388268762004))) (.side
(.leaf 37022) (.leaf 32335))) (by decide +kernel)

private theorem LeafMid500p161 : Certified 3 500 579 0 144 75 146 :=
  timeCert 8 12 (by decide +kernel) LeafMid500p159 LeafMid500p160

private theorem LeafMid500p162 : Certified 3 500 579 145 288 75 146 :=
  leafCert (.time 8 12
(.leaf 25162) (.leaf 130913477253081765809488586)) (by decide +kernel)

private theorem LeafMid500p163 : Certified 3 500 579 0 288 75 146 :=
  sideCert LeafMid500p161 LeafMid500p162

private theorem LeafMid500p164 : Certified 3 500 579 0 288 3 146 :=
  sizeCert LeafMid500p158 LeafMid500p163

private theorem LeafMid500p165 : Certified 3 500 579 289 576 3 74 :=
  leafCert (.side
(.time 8 12
(.leaf 355608217350704428129000242301905071946768843658) (.leaf 412698125058942823133647193537091864621446857610)) (.leaf 14233865398518590040259434980263991272531336094633114469256)) (by decide +kernel)

private theorem LeafMid500p166 : Certified 3 500 579 289 576 75 146 :=
  leafCert (.leaf 18504) (by decide +kernel)

private theorem LeafMid500p167 : Certified 3 500 579 289 576 3 146 :=
  sizeCert LeafMid500p165 LeafMid500p166

private theorem LeafMid500p168 : Certified 3 500 579 0 576 3 146 :=
  sideCert LeafMid500p164 LeafMid500p167

private theorem LeafMid500p169 : Certified 3 500 579 0 576 147 290 :=
  leafCert (.side
(.size
(.side
(.time 8 12
(.leaf 34442) (.leaf 37002)) (.leaf 27720)) (.leaf 0)) (.leaf 18504)) (by decide +kernel)

private theorem LeafMid500p170 : Certified 3 500 579 0 576 3 290 :=
  sizeCert LeafMid500p168 LeafMid500p169

theorem clear3_500_579 : Clear 3 500 579 :=
  checked 3 (by decide +kernel) LeafMid500p170

private theorem LeafMid500p172 : Certified 4 500 539 0 72 8 41 :=
  leafCert (.time 26 28
(.side
(.leaf 193982308450560712735943268570118660482743383881155294) (.leaf 145515069366119560495236318)) (.side
(.leaf 201465202542685706500985659146769907341362304032178910) (.leaf 151559712299250761718039774))) (by decide +kernel)

private theorem LeafMid500p173 : Certified 4 500 539 73 144 8 41 :=
  leafCert (.time 26 28
(.side
(.leaf 166669765852120799000552806416316763411413316518019806) (.leaf 153142106473977658895190767927147122651868132478550740)) (.side
(.leaf 36878265041886279240329968747742) (.leaf 160624994857111881836393634270654491712506507165696724))) (by decide +kernel)

private theorem LeafMid500p174 : Certified 4 500 539 0 144 8 41 :=
  sideCert LeafMid500p172 LeafMid500p173

private theorem LeafMid500p175 : Certified 4 500 539 0 144 42 74 :=
  leafCert (.side
(.time 26 28
(.size
(.side
(.leaf 2280250137904350) (.leaf 30814)) (.side
(.leaf 33182) (.leaf 30814))) (.size
(.side
(.leaf 2368211068126430) (.leaf 32094)) (.side
(.leaf 34462) (.leaf 32094)))) (.time 26 28
(.size
(.side
(.leaf 513590675091190449374) (.leaf 471905356252984640724)) (.side
(.leaf 28510) (.leaf 26196))) (.size
(.side
(.leaf 2047153672815838) (.leaf 494963786345121580244)) (.side
(.leaf 29790) (.leaf 27476))))) (by decide +kernel)

private theorem LeafMid500p176 : Certified 4 500 539 0 144 8 74 :=
  sizeCert LeafMid500p174 LeafMid500p175

private theorem LeafMid500p177 : Certified 4 540 579 0 72 12 43 :=
  leafCert (.time 30 32
(.side
(.leaf 208948113761783012737546622422852787593922860843270878) (.leaf 601212709441310819550)) (.side
(.leaf 3149484931388688168647256656382443826709214) (.leaf 624271157125633803486))) (by decide +kernel)

private theorem LeafMid500p178 : Certified 4 540 579 73 144 12 43 :=
  leafCert (.time 30 32
(.side
(.leaf 146723990574048171242554590) (.leaf 641280682526573580847154619652411865850224575188)) (.side
(.leaf 582765965367601267934) (.leaf 2555182106623704000123527529515749527782612))) (by decide +kernel)

private theorem LeafMid500p179 : Certified 4 540 579 0 144 12 43 :=
  sideCert LeafMid500p177 LeafMid500p178

private theorem LeafMid500p180 : Certified 4 540 579 0 144 44 74 :=
  leafCert (.side
(.time 30 32
(.size
(.side
(.leaf 2456171998348510) (.leaf 33374)) (.leaf 168786868335200711160103646)) (.size
(.side
(.leaf 2544132928570590) (.leaf 34654)) (.leaf 174831497433273857033634526))) (.time 30 32
(.size
(.side
(.leaf 8144815838) (.leaf 518022216437325628628)) (.side
(.leaf 31070) (.leaf 28756))) (.size
(.side
(.leaf 8480361182) (.leaf 541080646529462568148)) (.side
(.leaf 32350) (.leaf 30036))))) (by decide +kernel)

private theorem LeafMid500p181 : Certified 4 540 579 0 144 12 74 :=
  sizeCert LeafMid500p179 LeafMid500p180

private theorem LeafMid500p182 : Certified 4 500 579 0 144 3 74 :=
  timeCert 8 12 (by decide +kernel) LeafMid500p176 LeafMid500p181

private theorem LeafMid500p183 : Certified 4 500 539 145 288 8 41 :=
  leafCert (.side
(.time 26 28
(.leaf 139614447095834518789828729437977481892322948439081674) (.side
(.leaf 561243307583692593142051831500675333276579922639) (.leaf 107943935103177373939926218))) (.leaf 1748542752592738370310696932956068391683274)) (by decide +kernel)

private theorem LeafMid500p184 : Certified 4 500 539 145 288 42 74 :=
  leafCert (.side
(.time 26 28
(.leaf 112779619934891816862090442) (.leaf 8165540534008574180956977654426763978)) (.leaf 20554)) (by decide +kernel)

private theorem LeafMid500p185 : Certified 4 500 539 145 288 8 74 :=
  sizeCert LeafMid500p183 LeafMid500p184

private theorem LeafMid500p186 : Certified 4 540 579 145 288 12 43 :=
  leafCert (.side
(.time 30 32
(.side
(.leaf 2249863668204549458931638972593874129650900) (.leaf 113998008970245193562326220)) (.side
(.leaf 34330574722406564744185429099732) (.leaf 120042619621574265659196620))) (.leaf 515460138603110899312247557967187138397642163402)) (by decide +kernel)

private theorem LeafMid500p187 : Certified 4 540 579 145 288 44 74 :=
  leafCert (.side
(.time 30 32
(.leaf 589676757286464556397378777027100431068024013514) (.size
(.leaf 618221711310725586518596934515347587010229437132) (.leaf 27722))) (.leaf 23114)) (by decide +kernel)

private theorem LeafMid500p188 : Certified 4 540 579 145 288 12 74 :=
  sizeCert LeafMid500p186 LeafMid500p187

private theorem LeafMid500p189 : Certified 4 500 579 145 288 3 74 :=
  timeCert 8 12 (by decide +kernel) LeafMid500p185 LeafMid500p188

private theorem LeafMid500p190 : Certified 4 500 579 0 288 3 74 :=
  sideCert LeafMid500p182 LeafMid500p189

private theorem LeafMid500p191 : Certified 4 500 539 0 144 75 146 :=
  leafCert (.size
(.side
(.time 26 28
(.leaf 33182) (.leaf 34462)) (.time 26 28
(.leaf 7471105236) (.leaf 7806649556))) (.side
(.leaf 34462) (.leaf 29775))) (by decide +kernel)

private theorem LeafMid500p192 : Certified 4 540 579 0 144 75 146 :=
  leafCert (.size
(.side
(.time 30 32
(.leaf 35742) (.leaf 37022)) (.time 30 32
(.leaf 8142193876) (.leaf 8477738196))) (.side
(.leaf 37022) (.leaf 32340))) (by decide +kernel)

private theorem LeafMid500p193 : Certified 4 500 579 0 144 75 146 :=
  timeCert 8 12 (by decide +kernel) LeafMid500p191 LeafMid500p192

private theorem LeafMid500p194 : Certified 4 500 579 145 288 75 146 :=
  leafCert (.time 8 12
(.leaf 25162) (.leaf 7267157194)) (by decide +kernel)

private theorem LeafMid500p195 : Certified 4 500 579 0 288 75 146 :=
  sideCert LeafMid500p193 LeafMid500p194

private theorem LeafMid500p196 : Certified 4 500 579 0 288 3 146 :=
  sizeCert LeafMid500p190 LeafMid500p195

private theorem LeafMid500p197 : Certified 4 500 579 289 576 3 146 :=
  leafCert (.size
(.leaf 510840703147339199114437651677846149454671663769287481191942033596970173128) (.leaf 18504)) (by decide +kernel)

private theorem LeafMid500p198 : Certified 4 500 579 0 576 3 146 :=
  sideCert LeafMid500p196 LeafMid500p197

private theorem LeafMid500p199 : Certified 4 500 579 0 576 147 290 :=
  leafCert (.leaf 0) (by decide +kernel)

private theorem LeafMid500p200 : Certified 4 500 579 0 576 3 290 :=
  sizeCert LeafMid500p198 LeafMid500p199

theorem clear4_500_579 : Clear 4 500 579 :=
  checked 3 (by decide +kernel) LeafMid500p200
end Erdos272.Cross.Solver
