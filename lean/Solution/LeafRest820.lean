import Solution.LeafCertified
namespace Erdos272.Cross.Solver
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

private theorem LeafMid820p134 : Certified 3 820 859 0 112 37 58 :=
  leafCert (.side
(.time 56 57
(.leaf 66430361801672908722587265663902) (.leaf 68014921425180736630570620552094)) (.leaf 78607861992381205159630031117451923566793992171456852132766)) (by decide +kernel)

private theorem LeafMid820p135 : Certified 3 860 899 0 112 41 58 :=
  leafCert (.side
(.time 59 61
(.leaf 0) (.leaf 0)) (.leaf 82531050576997880637027399506956715076857964324246873703326)) (by decide +kernel)

private theorem LeafMid820p136 : Certified 3 820 899 0 112 3 58 :=
  timeCert 37 41 (by decide +kernel) LeafMid820p134 LeafMid820p135

private theorem LeafMid820p137 : Certified 3 820 859 113 224 37 58 :=
  leafCert (.side
(.time 56 57
(.leaf 836408731565513245982) (.leaf 859467161657650185502)) (.time 56 57
(.leaf 13901081701431543308461370944198280084) (.leaf 14316465450114329522202575164356428692))) (by decide +kernel)

private theorem LeafMid820p138 : Certified 3 860 899 113 224 41 58 :=
  leafCert (.side
(.leaf 5294051588184085851535739272430126492084138893095591355610640548365022) (.time 59 61
(.leaf 0) (.leaf 0))) (by decide +kernel)

private theorem LeafMid820p139 : Certified 3 820 899 113 224 3 58 :=
  timeCert 37 41 (by decide +kernel) LeafMid820p137 LeafMid820p138

private theorem LeafMid820p140 : Certified 3 820 899 0 224 3 58 :=
  sideCert LeafMid820p136 LeafMid820p139

private theorem LeafMid820p141 : Certified 3 820 859 0 112 59 114 :=
  leafCert (.size
(.side
(.leaf 321191398118629602185596154969108384050992162916533150) (.leaf 16645860829076401897715909100947637150)) (.side
(.leaf 54942) (.leaf 51294))) (by decide +kernel)

private theorem LeafMid820p142 : Certified 3 860 899 0 112 59 114 :=
  leafCert (.size
(.side
(.leaf 336157174884898048068001887656123122172268912156607390) (.leaf 66668040849049513469536611337118)) (.side
(.leaf 57502) (.leaf 53854))) (by decide +kernel)

private theorem LeafMid820p143 : Certified 3 820 899 0 112 59 114 :=
  timeCert 37 41 (by decide +kernel) LeafMid820p141 LeafMid820p142

private theorem LeafMid820p144 : Certified 3 820 859 113 224 59 114 :=
  leafCert (.size
(.side
(.leaf 73115397973917859491273715372145215452704431157550821933982) (.time 56 57
(.leaf 3644085348463708136070659070922264146871188) (.leaf 3752975705878408444378938945300429974537108))) (.side
(.leaf 47710) (.leaf 11564746004))) (by decide +kernel)

private theorem LeafMid820p145 : Certified 3 860 899 113 224 59 114 :=
  leafCert (.size
(.side
(.leaf 293878855520189688450205692815306486979662095553397662) (.time 59 61
(.leaf 3861866063293108752687218819678595802203028) (.leaf 15147232947478995241485214577509532564))) (.side
(.leaf 50270) (.leaf 12235834644))) (by decide +kernel)

private theorem LeafMid820p146 : Certified 3 820 899 113 224 59 114 :=
  timeCert 37 41 (by decide +kernel) LeafMid820p144 LeafMid820p145

private theorem LeafMid820p147 : Certified 3 820 899 0 224 59 114 :=
  sideCert LeafMid820p143 LeafMid820p146

private theorem LeafMid820p148 : Certified 3 820 899 0 224 3 114 :=
  sizeCert LeafMid820p140 LeafMid820p147

private theorem LeafMid820p149 : Certified 3 820 859 225 336 37 58 :=
  leafCert (.side
(.time 56 57
(.leaf 12736384606161725981146000441302844303) (.leaf 13151768354844512191428440147640451983)) (.leaf 14839279585358278530717494410939701222871838839370843352811963274)) (by decide +kernel)

private theorem LeafMid820p150 : Certified 3 860 899 225 336 41 58 :=
  leafCert (.side
(.time 59 61
(.leaf 0) (.leaf 0)) (.leaf 15868523405771164575991599155563149299902099499416279630134379404)) (by decide +kernel)

private theorem LeafMid820p151 : Certified 3 820 899 225 336 3 58 :=
  timeCert 37 41 (by decide +kernel) LeafMid820p149 LeafMid820p150

private theorem LeafMid820p152 : Certified 3 820 899 337 448 3 58 :=
  leafCert (.time 37 41
(.leaf 2837446368278037092300678926846095518073738) (.leaf 3055227083107437708917235216837913352864650)) (by decide +kernel)

private theorem LeafMid820p153 : Certified 3 820 899 225 448 3 58 :=
  sideCert LeafMid820p151 LeafMid820p152

private theorem LeafMid820p154 : Certified 3 820 859 225 336 59 114 :=
  leafCert (.size
(.side
(.leaf 4267993693031625676463614794976433129335217876303717021983817615540943) (.leaf 11987071259574694860654305130924475274)) (.leaf 10622600074)) (by decide +kernel)

private theorem LeafMid820p155 : Certified 3 860 899 225 336 59 114 :=
  leafCert (.size
(.side
(.time 59 61
(.leaf 932327642353027713397022709746893986511412003727) (.leaf 3665438065365398066637043844235112230159252)) (.leaf 3360119710022987072278588994412775633060746)) (.leaf 203449040265043960004084618)) (by decide +kernel)

private theorem LeafMid820p156 : Certified 3 820 899 225 336 59 114 :=
  timeCert 37 41 (by decide +kernel) LeafMid820p154 LeafMid820p155

private theorem LeafMid820p157 : Certified 3 820 899 337 448 59 114 :=
  leafCert (.leaf 55038080456943257515001031446122026609984883680053603861386) (by decide +kernel)

private theorem LeafMid820p158 : Certified 3 820 899 225 448 59 114 :=
  sideCert LeafMid820p156 LeafMid820p157

private theorem LeafMid820p159 : Certified 3 820 899 225 448 3 114 :=
  sizeCert LeafMid820p153 LeafMid820p158

private theorem LeafMid820p160 : Certified 3 820 899 0 448 3 114 :=
  sideCert LeafMid820p148 LeafMid820p159

private theorem LeafMid820p161 : Certified 3 820 899 0 448 115 226 :=
  leafCert (.side
(.size
(.side
(.time 37 41
(.leaf 54942) (.leaf 57502)) (.time 37 41
(.size
(.leaf 12504269716) (.leaf 47700)) (.size
(.leaf 3453841291871124) (.leaf 50260)))) (.side
(.leaf 57502) (.leaf 50255))) (.size
(.leaf 11293688714) (.leaf 43082))) (by decide +kernel)

private theorem LeafMid820p162 : Certified 3 820 899 0 448 3 226 :=
  sizeCert LeafMid820p160 LeafMid820p161

private theorem LeafMid820p163 : Certified 3 820 899 449 672 3 114 :=
  leafCert (.leaf 982419629179284903337812673381790927399478221023411400061543757790775349688879709265571790626870526858) (by decide +kernel)

private theorem LeafMid820p164 : Certified 3 820 899 673 896 3 114 :=
  leafCert (.leaf 321309818067703469007213794557042058217589310728) (by decide +kernel)

private theorem LeafMid820p165 : Certified 3 820 899 449 896 3 114 :=
  sideCert LeafMid820p163 LeafMid820p164

private theorem LeafMid820p166 : Certified 3 820 899 449 896 115 226 :=
  leafCert (.leaf 28744) (by decide +kernel)

private theorem LeafMid820p167 : Certified 3 820 899 449 896 3 226 :=
  sizeCert LeafMid820p165 LeafMid820p166

private theorem LeafMid820p168 : Certified 3 820 899 0 896 3 226 :=
  sideCert LeafMid820p162 LeafMid820p167

private theorem LeafMid820p169 : Certified 3 820 899 0 896 227 450 :=
  leafCert (.side
(.size
(.side
(.size
(.leaf 57484) (.leaf 57482)) (.leaf 43082)) (.leaf 0)) (.leaf 28744)) (by decide +kernel)

private theorem LeafMid820p170 : Certified 3 820 899 0 896 3 450 :=
  sizeCert LeafMid820p168 LeafMid820p169

theorem clear3_820_899 : Clear 3 820 899 :=
  checked 3 (by decide +kernel) LeafMid820p170

private theorem LeafMid820p172 : Certified 4 820 859 0 112 37 58 :=
  leafCert (.side
(.time 56 57
(.leaf 253411712601783269687035102) (.leaf 259456341699856415560565982)) (.leaf 4363612665793479643674273790831618361394398)) (by decide +kernel)

private theorem LeafMid820p173 : Certified 4 860 899 0 112 41 58 :=
  leafCert (.side
(.time 59 61
(.leaf 0) (.leaf 0)) (.leaf 17476628801814576192854916988944254174)) (by decide +kernel)

private theorem LeafMid820p174 : Certified 4 820 899 0 112 3 58 :=
  timeCert 37 41 (by decide +kernel) LeafMid820p172 LeafMid820p173

private theorem LeafMid820p175 : Certified 4 820 859 113 224 37 58 :=
  leafCert (.side
(.leaf 5024451992956947436452878099912601634056535031717674619477012306723550) (.time 56 57
(.leaf 202287372878091818311353556) (.leaf 208332001976164964184884436))) (by decide +kernel)

private theorem LeafMid820p176 : Certified 4 860 899 113 224 41 58 :=
  leafCert (.side
(.leaf 1121059111581612377524130919496107669069273498846) (.time 59 61
(.leaf 0) (.leaf 0))) (by decide +kernel)

private theorem LeafMid820p177 : Certified 4 820 899 113 224 3 58 :=
  timeCert 37 41 (by decide +kernel) LeafMid820p175 LeafMid820p176

private theorem LeafMid820p178 : Certified 4 820 899 0 224 3 58 :=
  sideCert LeafMid820p174 LeafMid820p177

private theorem LeafMid820p179 : Certified 4 820 899 0 112 59 114 :=
  leafCert (.time 37 41
(.size
(.side
(.leaf 1225247997146005640931671128882384986503189627614) (.leaf 924030730731227972830)) (.side
(.leaf 54942) (.leaf 51294))) (.size
(.side
(.leaf 4891730899254776138969431181565722625574110) (.leaf 3700819362318046)) (.side
(.leaf 57502) (.leaf 53854)))) (by decide +kernel)

private theorem LeafMid820p180 : Certified 4 820 859 113 224 59 114 :=
  leafCert (.size
(.side
(.leaf 59062140874473736849488877192414) (.leaf 257902543837922114535710599957416032752601107159581908)) (.side
(.leaf 47710) (.leaf 44116))) (by decide +kernel)

private theorem LeafMid820p181 : Certified 4 860 899 113 224 59 114 :=
  leafCert (.size
(.side
(.leaf 237393427045145359345517790) (.leaf 71530802015948117068961152546457192806181355291447531668692)) (.side
(.leaf 50270) (.leaf 46676))) (by decide +kernel)

private theorem LeafMid820p182 : Certified 4 820 899 113 224 59 114 :=
  timeCert 37 41 (by decide +kernel) LeafMid820p180 LeafMid820p181

private theorem LeafMid820p183 : Certified 4 820 899 0 224 59 114 :=
  sideCert LeafMid820p179 LeafMid820p182

private theorem LeafMid820p184 : Certified 4 820 899 0 224 3 114 :=
  sizeCert LeafMid820p178 LeafMid820p183

private theorem LeafMid820p185 : Certified 4 820 859 225 336 37 58 :=
  leafCert (.side
(.time 56 57
(.leaf 707011270856702428367) (.leaf 2785338490619604)) (.leaf 215951634915579194422734210710977653157684901670028492)) (by decide +kernel)

private theorem LeafMid820p186 : Certified 4 860 899 225 336 41 58 :=
  leafCert (.side
(.leaf 311857318752586839036628268802011624352449501499270984203375839659140407920427732) (.leaf 230917411681847640305139943397992391278961650910102732)) (by decide +kernel)

private theorem LeafMid820p187 : Certified 4 820 899 225 336 3 58 :=
  timeCert 37 41 (by decide +kernel) LeafMid820p185 LeafMid820p186

private theorem LeafMid820p188 : Certified 4 820 899 337 448 3 58 :=
  leafCert (.leaf 4682125764305480742994261601743531378758378490647191599060342604076160978821515583899216026010314) (by decide +kernel)

private theorem LeafMid820p189 : Certified 4 820 899 225 448 3 58 :=
  sideCert LeafMid820p187 LeafMid820p188

private theorem LeafMid820p190 : Certified 4 820 899 225 336 59 114 :=
  leafCert (.time 37 41
(.size
(.side
(.leaf 3447657599767197402175867095650278458524879) (.leaf 2538360688608970)) (.leaf 40522)) (.size
(.side
(.leaf 251916267385424695589465472416498125809065987624928468) (.leaf 186533539700378870335145164)) (.leaf 776096488796967142602))) (by decide +kernel)

private theorem LeafMid820p191 : Certified 4 820 899 337 448 59 114 :=
  leafCert (.leaf 44459400076615701180041319154890) (by decide +kernel)

private theorem LeafMid820p192 : Certified 4 820 899 225 448 59 114 :=
  sideCert LeafMid820p190 LeafMid820p191

private theorem LeafMid820p193 : Certified 4 820 899 225 448 3 114 :=
  sizeCert LeafMid820p189 LeafMid820p192

private theorem LeafMid820p194 : Certified 4 820 899 0 448 3 114 :=
  sideCert LeafMid820p184 LeafMid820p193

private theorem LeafMid820p195 : Certified 4 820 899 0 448 115 226 :=
  leafCert (.side
(.size
(.side
(.time 37 41
(.leaf 14402717406) (.leaf 57502)) (.time 37 41
(.leaf 59049754173283673571153572528852) (.leaf 16310307206107215786459403576585224916))) (.side
(.leaf 57502) (.leaf 50260))) (.leaf 53332950651426624774593862698186)) (by decide +kernel)

private theorem LeafMid820p196 : Certified 4 820 899 0 448 3 226 :=
  sizeCert LeafMid820p194 LeafMid820p195

private theorem LeafMid820p197 : Certified 4 820 899 449 896 3 226 :=
  leafCert (.size
(.leaf 793536557032063452288024024508905124220170080391553057274256946217617458376) (.leaf 28744)) (by decide +kernel)

private theorem LeafMid820p198 : Certified 4 820 899 0 896 3 226 :=
  sideCert LeafMid820p196 LeafMid820p197

private theorem LeafMid820p199 : Certified 4 820 899 0 896 227 450 :=
  leafCert (.leaf 0) (by decide +kernel)

private theorem LeafMid820p200 : Certified 4 820 899 0 896 3 450 :=
  sizeCert LeafMid820p198 LeafMid820p199

theorem clear4_820_899 : Clear 4 820 899 :=
  checked 3 (by decide +kernel) LeafMid820p200
end Erdos272.Cross.Solver
