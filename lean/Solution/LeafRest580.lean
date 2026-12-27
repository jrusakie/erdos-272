import Solution.LeafCertified
namespace Erdos272.Cross.Solver
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

private theorem LeafMid580p138 : Certified 3 580 619 0 82 15 43 :=
  leafCert (.time 34 35
(.side
(.leaf 12429714591522777448101842178939552670) (.leaf 168182407731262794132620190)) (.side
(.leaf 12845098340205563658384281885277160350) (.leaf 174227043746878161786766238))) (by decide +kernel)

private theorem LeafMid580p139 : Certified 3 580 619 83 164 15 43 :=
  leafCert (.time 34 35
(.side
(.leaf 735701973213646952908495567550558072499225494430) (.leaf 46520468054391575555949111023618308272271663065666012840660)) (.side
(.leaf 11121255783172000885712157103976088478) (.leaf 184944364975325793923784773328434381393170564937417428))) (by decide +kernel)

private theorem LeafMid580p140 : Certified 3 580 619 0 164 15 43 :=
  sideCert LeafMid580p138 LeafMid580p139

private theorem LeafMid580p141 : Certified 3 620 659 0 82 19 43 :=
  leafCert (.time 37 39
(.side
(.leaf 13260482088888349868666721591614768030) (.leaf 687681857471229986078)) (.side
(.leaf 13675865837571136078949161297952375710) (.leaf 2711258729547038))) (by decide +kernel)

private theorem LeafMid580p142 : Certified 3 620 659 83 164 19 43 :=
  leafCert (.time 37 39
(.side
(.leaf 11536639531855693797276836809835807646) (.leaf 734051717218246524295759733855978967490421064596)) (.side
(.leaf 45593355060421387935485206725534) (.leaf 2909075435914481054989769918869644810126228))) (by decide +kernel)

private theorem LeafMid580p143 : Certified 3 620 659 0 164 19 43 :=
  sideCert LeafMid580p141 LeafMid580p142

private theorem LeafMid580p144 : Certified 3 580 659 0 164 3 43 :=
  timeCert 15 19 (by decide +kernel) LeafMid580p140 LeafMid580p143

private theorem LeafMid580p145 : Certified 3 580 619 0 82 44 84 :=
  leafCert (.size
(.time 34 35
(.side
(.leaf 180876128837216400467035038) (.leaf 9335997726)) (.side
(.leaf 186920757935289546340565918) (.leaf 9671542046))) (.time 34 35
(.side
(.leaf 38302) (.leaf 35614)) (.leaf 12845096914095918311614516869771821790))) (by decide +kernel)

private theorem LeafMid580p146 : Certified 3 580 619 83 164 44 84 :=
  leafCert (.size
(.time 34 35
(.side
(.leaf 10705872034489214675429717397638480798) (.leaf 9851090151773471060384108321705034644)) (.side
(.leaf 11121255783172000885712157103976088478) (.leaf 10266473900456257270666548028042642324))) (.time 34 35
(.side
(.leaf 32990) (.leaf 30356)) (.side
(.leaf 34270) (.leaf 31636)))) (by decide +kernel)

private theorem LeafMid580p147 : Certified 3 580 619 0 164 44 84 :=
  sideCert LeafMid580p145 LeafMid580p146

private theorem LeafMid580p148 : Certified 3 620 659 0 82 44 84 :=
  leafCert (.size
(.time 37 39
(.side
(.leaf 50584725672042582359990951478174) (.leaf 10007086366)) (.side
(.leaf 52169287108939139689918068425630) (.leaf 10342630686))) (.time 37 39
(.leaf 13260480662778704521896956576109429470) (.leaf 52169282575460398606031022195614))) (by decide +kernel)

private theorem LeafMid580p149 : Certified 3 620 659 83 164 44 84 :=
  leafCert (.size
(.time 37 39
(.side
(.leaf 44008786369969912917783041541022) (.leaf 10681857649139043480948987734380250004)) (.side
(.leaf 173924805374432282712474526) (.leaf 2909075435914481054989769918869644810126228))) (.time 37 39
(.side
(.leaf 35550) (.leaf 32916)) (.side
(.leaf 36830) (.leaf 34196)))) (by decide +kernel)

private theorem LeafMid580p150 : Certified 3 620 659 0 164 44 84 :=
  sideCert LeafMid580p148 LeafMid580p149

private theorem LeafMid580p151 : Certified 3 580 659 0 164 44 84 :=
  timeCert 15 19 (by decide +kernel) LeafMid580p147 LeafMid580p150

private theorem LeafMid580p152 : Certified 3 580 659 0 164 3 84 :=
  sizeCert LeafMid580p144 LeafMid580p151

private theorem LeafMid580p153 : Certified 3 580 619 165 328 15 43 :=
  leafCert (.side
(.time 34 35
(.leaf 42483869129119966707749089975432390537804851093020747498186) (.side
(.leaf 169575213645649867488720457788816086593663842104640207) (.leaf 32654402048585444511614547526538))) (.leaf 36402948149225983884532733012268256070412351716327636337546)) (by decide +kernel)

private theorem LeafMid580p154 : Certified 3 620 659 165 246 19 43 :=
  leafCert (.time 37 39
(.side
(.leaf 675423057665954934806531235245984861962517611407) (.leaf 34238963485482001841541664473996)) (.side
(.leaf 2685850203214345422957796176394404863411092) (.leaf 35826002625290628348636090598284))) (by decide +kernel)

private theorem LeafMid580p155 : Certified 3 620 659 247 328 19 43 :=
  leafCert (.leaf 40326123264630724474760899985479058447244988107091022971786) (by decide +kernel)

private theorem LeafMid580p156 : Certified 3 620 659 165 328 19 43 :=
  sideCert LeafMid580p154 LeafMid580p155

private theorem LeafMid580p157 : Certified 3 580 659 165 328 3 43 :=
  timeCert 15 19 (by decide +kernel) LeafMid580p153 LeafMid580p156

private theorem LeafMid580p158 : Certified 3 580 619 165 328 44 84 :=
  leafCert (.side
(.size
(.time 34 35
(.leaf 8996308269057727445338499245771588490) (.leaf 169545983501399098083122018253387898368465787242939082)) (.leaf 1993002652795786)) (.leaf 427914229590104999178)) (by decide +kernel)

private theorem LeafMid580p159 : Certified 3 620 659 165 328 44 84 :=
  leafCert (.side
(.size
(.time 37 39
(.side
(.leaf 9828698365381315807886682497417479055) (.leaf 498242414982742934410)) (.side
(.leaf 2685424848633095291862524974831276182471567) (.leaf 136655888767364632560010124))) (.leaf 39071876865373385350860799214474)) (.leaf 32575172072682450752077241516938)) (by decide +kernel)

private theorem LeafMid580p160 : Certified 3 580 659 165 328 44 84 :=
  timeCert 15 19 (by decide +kernel) LeafMid580p158 LeafMid580p159

private theorem LeafMid580p161 : Certified 3 580 659 165 328 3 84 :=
  sizeCert LeafMid580p157 LeafMid580p160

private theorem LeafMid580p162 : Certified 3 580 659 0 328 3 84 :=
  sideCert LeafMid580p152 LeafMid580p161

private theorem LeafMid580p163 : Certified 3 580 659 0 164 85 125 :=
  leafCert (.time 15 19
(.side
(.size
(.leaf 10376184734) (.leaf 39582)) (.size
(.time 34 35
(.leaf 32980) (.leaf 34260)) (.leaf 34255))) (.side
(.leaf 759162911591916635038) (.size
(.time 37 39
(.leaf 35540) (.leaf 36820)) (.leaf 36820)))) (by decide +kernel)

private theorem LeafMid580p164 : Certified 3 580 659 0 164 126 166 :=
  leafCert (.time 15 19
(.side
(.leaf 39582) (.leaf 34255)) (.side
(.leaf 42142) (.leaf 36820))) (by decide +kernel)

private theorem LeafMid580p165 : Certified 3 580 659 0 164 85 166 :=
  sizeCert LeafMid580p163 LeafMid580p164

private theorem LeafMid580p166 : Certified 3 580 659 165 328 85 166 :=
  leafCert (.size
(.time 15 19
(.leaf 29002) (.leaf 31562)) (.leaf 31562)) (by decide +kernel)

private theorem LeafMid580p167 : Certified 3 580 659 0 328 85 166 :=
  sideCert LeafMid580p165 LeafMid580p166

private theorem LeafMid580p168 : Certified 3 580 659 0 328 3 166 :=
  sizeCert LeafMid580p162 LeafMid580p167

private theorem LeafMid580p169 : Certified 3 580 659 329 492 3 84 :=
  leafCert (.size
(.leaf 2218512416991631718828398525293843049897955036462523756102247650952074) (.leaf 6836312775908145853152052772338140042)) (by decide +kernel)

private theorem LeafMid580p170 : Certified 3 580 659 493 656 3 84 :=
  leafCert (.leaf 16195468670301551075182607522395159083965963769587802571656) (by decide +kernel)

private theorem LeafMid580p171 : Certified 3 580 659 329 656 3 84 :=
  sideCert LeafMid580p169 LeafMid580p170

private theorem LeafMid580p172 : Certified 3 580 659 329 656 85 166 :=
  leafCert (.leaf 21064) (by decide +kernel)

private theorem LeafMid580p173 : Certified 3 580 659 329 656 3 166 :=
  sizeCert LeafMid580p171 LeafMid580p172

private theorem LeafMid580p174 : Certified 3 580 659 0 656 3 166 :=
  sideCert LeafMid580p168 LeafMid580p173

private theorem LeafMid580p175 : Certified 3 580 659 0 656 167 330 :=
  leafCert (.side
(.size
(.side
(.size
(.time 15 19
(.leaf 39562) (.leaf 42124)) (.leaf 42122)) (.leaf 31560)) (.leaf 0)) (.leaf 21064)) (by decide +kernel)

private theorem LeafMid580p176 : Certified 3 580 659 0 656 3 330 :=
  sizeCert LeafMid580p174 LeafMid580p175

theorem clear3_580_659 : Clear 3 580 659 :=
  checked 3 (by decide +kernel) LeafMid580p176

private theorem LeafMid580p178 : Certified 4 580 619 0 82 15 43 :=
  leafCert (.time 34 35
(.side
(.leaf 3258375288803388476955536530760609654375134) (.leaf 641564979694736508126)) (.side
(.leaf 12845099053261141911559358234934904030) (.leaf 664623444971245536478))) (by decide +kernel)

private theorem LeafMid580p179 : Certified 4 580 619 83 164 15 43 :=
  leafCert (.time 34 35
(.side
(.leaf 155790934221157890052850910) (.leaf 37578929385486790899502303675604)) (.side
(.leaf 161835581765975109635933406) (.leaf 39163492635772077651373182682324))) (by decide +kernel)

private theorem LeafMid580p180 : Certified 4 580 619 0 164 15 43 :=
  sideCert LeafMid580p178 LeafMid580p179

private theorem LeafMid580p181 : Certified 4 620 659 0 82 19 43 :=
  leafCert (.time 37 39
(.side
(.leaf 50584737156854009644013072155870) (.leaf 10007086814)) (.side
(.leaf 199010032272380883048596702) (.leaf 10342631134))) (by decide +kernel)

private theorem LeafMid580p182 : Certified 4 620 659 83 164 19 43 :=
  leafCert (.time 37 39
(.side
(.leaf 640412040597943616734) (.leaf 40748060721765254547779187901652)) (.side
(.leaf 9654765278) (.leaf 161486108019354009888359636))) (by decide +kernel)

private theorem LeafMid580p183 : Certified 4 620 659 0 164 19 43 :=
  sideCert LeafMid580p181 LeafMid580p182

private theorem LeafMid580p184 : Certified 4 580 659 0 164 3 43 :=
  timeCert 15 19 (by decide +kernel) LeafMid580p180 LeafMid580p183

private theorem LeafMid580p185 : Certified 4 580 619 0 82 44 84 :=
  leafCert (.size
(.time 34 35
(.side
(.leaf 689987665295970927838) (.leaf 9335998686)) (.side
(.leaf 713046095388107867358) (.leaf 9671543006))) (.time 34 35
(.side
(.leaf 38302) (.leaf 35614)) (.side
(.leaf 39582) (.leaf 36894)))) (by decide +kernel)

private theorem LeafMid580p186 : Certified 4 580 619 83 164 44 84 :=
  leafCert (.size
(.time 34 35
(.side
(.leaf 594295180413669737694) (.leaf 143352239171878645977318612)) (.side
(.leaf 617353628097992721630) (.leaf 149396849823207718141297876))) (.time 34 35
(.side
(.leaf 32990) (.leaf 30356)) (.side
(.leaf 34270) (.leaf 31636)))) (by decide +kernel)

private theorem LeafMid580p187 : Certified 4 580 619 0 164 44 84 :=
  sideCert LeafMid580p185 LeafMid580p186

private theorem LeafMid580p188 : Certified 4 620 659 0 82 44 84 :=
  leafCert (.size
(.time 37 39
(.side
(.leaf 192965421621051810884617438) (.leaf 10007087326)) (.side
(.leaf 199010050719124956758148318) (.leaf 10342631646))) (.time 37 39
(.side
(.leaf 40862) (.leaf 38174)) (.leaf 52169285900011014205891333849822))) (by decide +kernel)

private theorem LeafMid580p189 : Certified 4 620 659 83 164 44 84 :=
  leafCert (.size
(.time 37 39
(.side
(.leaf 9319220958) (.leaf 155441478921280864014828756)) (.side
(.leaf 9654765278) (.leaf 161486108019354009888359636))) (.time 37 39
(.side
(.leaf 35550) (.leaf 32916)) (.side
(.leaf 36830) (.leaf 34196)))) (by decide +kernel)

private theorem LeafMid580p190 : Certified 4 620 659 0 164 44 84 :=
  sideCert LeafMid580p188 LeafMid580p189

private theorem LeafMid580p191 : Certified 4 580 659 0 164 44 84 :=
  timeCert 15 19 (by decide +kernel) LeafMid580p187 LeafMid580p190

private theorem LeafMid580p192 : Certified 4 580 659 0 164 3 84 :=
  sizeCert LeafMid580p184 LeafMid580p191

private theorem LeafMid580p193 : Certified 4 580 619 165 328 15 43 :=
  leafCert (.side
(.time 34 35
(.leaf 162063112245237187613437328468499589074238072366301898) (.leaf 44445466788740922086082451350008024632307791146448685892298)) (.leaf 7708622847241863721813701433485690058)) (by decide +kernel)

private theorem LeafMid580p194 : Certified 4 620 659 165 328 19 43 :=
  leafCert (.side
(.time 37 39
(.leaf 12165334973946732790632722536809872028051590064746648430607073996) (.leaf 12680358227877871794008151364385069745981423485094296499686212300)) (.leaf 8539387809302608903849247946802988234)) (by decide +kernel)

private theorem LeafMid580p195 : Certified 4 580 659 165 328 3 43 :=
  timeCert 15 19 (by decide +kernel) LeafMid580p193 LeafMid580p194

private theorem LeafMid580p196 : Certified 4 580 619 165 328 44 84 :=
  leafCert (.side
(.size
(.time 34 35
(.leaf 130913507229111254482683082) (.leaf 2467219028452693754729119170399018236249290)) (.leaf 29002)) (.leaf 23754)) (by decide +kernel)

private theorem LeafMid580p197 : Certified 4 620 659 165 328 44 84 :=
  leafCert (.side
(.size
(.time 37 39
(.leaf 46407061081049259824781135544760420387339777222843696677578) (.side
(.leaf 149094618368304060847621332) (.leaf 1988742515525324))) (.leaf 568570617967667578058)) (.leaf 6898058954)) (by decide +kernel)

private theorem LeafMid580p198 : Certified 4 580 659 165 328 44 84 :=
  timeCert 15 19 (by decide +kernel) LeafMid580p196 LeafMid580p197

private theorem LeafMid580p199 : Certified 4 580 659 165 328 3 84 :=
  sizeCert LeafMid580p195 LeafMid580p198

private theorem LeafMid580p200 : Certified 4 580 659 0 328 3 84 :=
  sideCert LeafMid580p192 LeafMid580p199

private theorem LeafMid580p201 : Certified 4 580 659 0 328 85 166 :=
  leafCert (.side
(.size
(.time 15 19
(.side
(.size
(.leaf 10376185054) (.leaf 39582)) (.size
(.leaf 161788321027443224661197524) (.leaf 34260))) (.side
(.size
(.leaf 11047273694) (.leaf 42142)) (.size
(.time 37 39
(.leaf 35540) (.leaf 36820)) (.leaf 36820)))) (.time 15 19
(.side
(.leaf 39582) (.leaf 34255)) (.side
(.leaf 42142) (.leaf 36820)))) (.size
(.leaf 568570617967667578058) (.leaf 31562))) (by decide +kernel)

private theorem LeafMid580p202 : Certified 4 580 659 0 328 3 166 :=
  sizeCert LeafMid580p200 LeafMid580p201

private theorem LeafMid580p203 : Certified 4 580 659 329 656 3 166 :=
  leafCert (.size
(.leaf 581514585738680261544392774448347516161005517802171653935508219289317409992) (.leaf 21064)) (by decide +kernel)

private theorem LeafMid580p204 : Certified 4 580 659 0 656 3 166 :=
  sideCert LeafMid580p202 LeafMid580p203

private theorem LeafMid580p205 : Certified 4 580 659 0 656 167 330 :=
  leafCert (.leaf 0) (by decide +kernel)

private theorem LeafMid580p206 : Certified 4 580 659 0 656 3 330 :=
  sizeCert LeafMid580p204 LeafMid580p205

theorem clear4_580_659 : Clear 4 580 659 :=
  checked 3 (by decide +kernel) LeafMid580p206
end Erdos272.Cross.Solver
