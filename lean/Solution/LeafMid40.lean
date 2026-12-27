import Solution.LeafCertified
namespace Erdos272.Cross.Solver
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

private theorem LeafMid40p0 : Certified 0 40 44 0 7 3 6 :=
  leafCert (.time 3 3
(.size
(.side
(.time 3 3
(.leaf 3206268772439959903967653658846) (.leaf 3285496934954224241561197609182)) (.time 3 3
(.leaf 198555082372644366123936767408217486000286) (.leaf 2968584284897166891187021807838))) (.side
(.leaf 225777713264694311177395156421567676154014) (.time 3 3
(.leaf 11022014287776096676479198) (.leaf 43198586862052049182)))) (.size
(.side
(.leaf 902811841841848274352396863710691550) (.leaf 819735092105291032295908922443170014)) (.side
(.leaf 13137636777944706945908958) (.leaf 11928710958330077771202782)))) (by decide +kernel)

private theorem LeafMid40p1 : Certified 0 40 44 8 14 3 6 :=
  leafCert (.time 3 3
(.size
(.side
(.time 3 3
(.leaf 12089580525781760867887118683507438710336663122346132) (.leaf 691874690356260769827305836403228884)) (.time 3 3
(.leaf 153722875663013849212578605142403228369103) (.leaf 159167601225860891415337203652324478419151))) (.side
(.time 3 3
(.leaf 175926384803953778828979292972763619262612) (.leaf 2639292187223410764695110418644)) (.time 3 3
(.leaf 2233248421021639863147789549836) (.leaf 2316189813358004026262066823375)))) (.size
(.side
(.side
(.leaf 2810127959868638215999933907166) (.leaf 10068100689786570588291348)) (.leaf 44579316152128255811267897025146500526909423823)) (.side
(.leaf 192259855339409088215747762737889932214420) (.leaf 2474646138386532697051108212943)))) (by decide +kernel)

private theorem LeafMid40p2 : Certified 0 40 44 0 14 3 6 :=
  sideCert LeafMid40p0 LeafMid40p1

private theorem LeafMid40p3 : Certified 0 40 44 0 14 7 9 :=
  leafCert (.side
(.time 3 3
(.side
(.leaf 47810246492166815966) (.leaf 2968583680431951232067094184094)) (.side
(.leaf 729284894) (.leaf 662176030))) (.time 3 3
(.side
(.time 3 3
(.leaf 37253817074506006740) (.leaf 558891284)) (.leaf 33614907888390635786)) (.side
(.leaf 2797747907786723780762270695572) (.leaf 523239692)))) (by decide +kernel)

private theorem LeafMid40p4 : Certified 0 40 44 0 14 3 9 :=
  sizeCert LeafMid40p2 LeafMid40p3

private theorem LeafMid40p5 : Certified 0 45 49 0 14 3 9 :=
  leafCert (.size
(.side
(.time 3 3
(.size
(.side
(.leaf 3681637445294091025871623684318) (.leaf 882042654407708963838274878393811166)) (.side
(.leaf 14044331142655678826938590) (.leaf 3364725701931398386469328912606))) (.size
(.side
(.leaf 3840094072554074604716005261534) (.leaf 3523181422497017254341829460190)) (.side
(.leaf 14648794052462993414291678) (.leaf 51269028598206955806)))) (.time 3 3
(.size
(.side
(.leaf 54681543263381467874483841845870333601199947924) (.leaf 186815503622411231309057345566023982514388)) (.side
(.leaf 208593450489989003042842227042242733801620) (.leaf 2718520349737675102288654368980))) (.size
(.side
(.leaf 219482652385196192080163489049347017933012) (.leaf 754182648799793505299189320020656340)) (.side
(.leaf 3193889324823261127849918070996) (.leaf 10974797360340551683014932))))) (.side
(.time 3 3
(.side
(.leaf 779616542) (.leaf 48963176792866685150)) (.side
(.leaf 813171038) (.leaf 746062174))) (.time 3 3
(.side
(.leaf 44171346102147088596) (.leaf 150564494901519)) (.side
(.leaf 177296372662548) (.leaf 609222996))))) (by decide +kernel)

private theorem LeafMid40p6 : Certified 0 40 49 0 14 3 9 :=
  timeCert 3 3 (by decide +kernel) LeafMid40p4 LeafMid40p5

private theorem LeafMid40p7 : Certified 0 40 49 15 28 3 9 :=
  leafCert (.time 3 3
(.size
(.side
(.time 3 3
(.size
(.leaf 142238447353968490939162969697292866552008) (.leaf 7895809585641121715847432)) (.leaf 40141450928570635850872509467226131482191855816)) (.leaf 6384656922822047847940424)) (.leaf 471859528)) (.size
(.side
(.time 3 3
(.size
(.side
(.leaf 44467795667227409161154714406336201272280481994) (.leaf 564014922433135086689062618608959754)) (.leaf 169460912092281277786130389988762632323272)) (.size
(.side
(.leaf 180690356114113703723277886980153850986700) (.leaf 2310002205174450658618791952650)) (.side
(.leaf 689278611251597778071278792200945868) (.leaf 33614943072832454986)))) (.leaf 142238447353968490939164122623195519910152)) (.side
(.time 3 3
(.leaf 136889317196040) (.leaf 38190573768472002824)) (.leaf 1672)))) (by decide +kernel)

private theorem LeafMid40p8 : Certified 0 40 49 0 28 3 9 :=
  sideCert LeafMid40p6 LeafMid40p7

private theorem LeafMid40p9 : Certified 0 40 49 0 28 10 16 :=
  leafCert (.side
(.time 3 3
(.size
(.side
(.time 3 3
(.size
(.side
(.leaf 2654) (.leaf 2388)) (.side
(.leaf 2654) (.leaf 2388))) (.size
(.side
(.leaf 2782) (.leaf 2526)) (.leaf 2772))) (.time 3 3
(.leaf 2120) (.size
(.leaf 2250) (.leaf 2250)))) (.side
(.time 3 3
(.leaf 2644) (.leaf 2772)) (.leaf 2248))) (.size
(.side
(.time 3 3
(.size
(.side
(.leaf 2974) (.leaf 2718)) (.leaf 2974)) (.size
(.leaf 14648791746611188074021022) (.leaf 3102))) (.time 3 3
(.size
(.leaf 640680204) (.leaf 2442)) (.leaf 675021007))) (.side
(.leaf 3092) (.leaf 2568)))) (.time 3 3
(.leaf 1800) (.leaf 2120))) (by decide +kernel)

private theorem LeafMid40p10 : Certified 0 40 49 0 28 3 16 :=
  sizeCert LeafMid40p8 LeafMid40p9

private theorem LeafMid40p11 : Certified 0 50 54 0 14 3 6 :=
  leafCert (.side
(.time 3 3
(.size
(.side
(.leaf 280223058125781623840259823083595585028318) (.leaf 258445028181216430457224876451933053255902)) (.side
(.leaf 4077778560096867617496637112542) (.leaf 3760865910039810267122461311198))) (.size
(.side
(.leaf 1110504191552518696534545935436873950) (.leaf 14951032424913270568648990)) (.side
(.leaf 16159951326981279882674398) (.leaf 57033644917334212894)))) (.time 3 3
(.size
(.side
(.leaf 4248089354702078058047460547502990974642399359179900846228) (.leaf 214038051437711440107507438842497459028180)) (.side
(.leaf 61817743615223864334679853856763664971250794644) (.leaf 816489894189259148329301244501819604))) (.size
(.side
(.leaf 247555909362996663069154832526175202967774) (.leaf 224927087179181470938335426280314041794772)) (.side
(.leaf 3602409282779826688278079733982) (.leaf 3273117487337525465443462021332))))) (by decide +kernel)

private theorem LeafMid40p12 : Certified 0 50 54 0 14 7 9 :=
  leafCert (.side
(.time 3 3
(.side
(.leaf 59339470334328307934) (.leaf 54727784315900920030)) (.side
(.leaf 897057054) (.leaf 829948318))) (.time 3 3
(.side
(.leaf 3431573207903144333315962568916) (.leaf 45324276402863735060)) (.side
(.leaf 13694875842778652788916436) (.leaf 47630119412094206228)))) (by decide +kernel)

private theorem LeafMid40p13 : Certified 0 50 54 0 14 3 9 :=
  sizeCert LeafMid40p11 LeafMid40p12

private theorem LeafMid40p14 : Certified 0 55 59 0 14 3 6 :=
  leafCert (.side
(.time 3 3
(.size
(.side
(.leaf 307445647479456700917329791678137041944798) (.leaf 4157010349393202493792259146014)) (.side
(.leaf 4473919372668189305464356864222) (.leaf 60492400635061731614))) (.size
(.side
(.leaf 17671115519041788165226782) (.leaf 16462194311117575464419614)) (.side
(.leaf 67409934060749324574) (.leaf 239556254761310)))) (.time 3 3
(.size
(.side
(.leaf 263889421436826841036775785438929443356894) (.leaf 241260620022199083045266893315053599064276)) (.side
(.leaf 1006657779012544826923006790295093470) (.leaf 920335752131793186635573577542271188))) (.size
(.side
(.leaf 15253261573969520602120478) (.leaf 3669260717765098077484068372756)) (.side
(.leaf 58186557625848037662) (.leaf 13997111909377124619780372))))) (by decide +kernel)

private theorem LeafMid40p15 : Certified 0 55 59 0 14 7 9 :=
  leafCert (.side
(.time 3 3
(.side
(.leaf 248352314229022) (.leaf 880279902)) (.leaf 318334454759627271123734115102214579552414)) (.time 3 3
(.side
(.leaf 14648794052462993414291678) (.leaf 13392648999569810032427284)) (.side
(.leaf 846725470) (.leaf 776995156)))) (by decide +kernel)

private theorem LeafMid40p16 : Certified 0 55 59 0 14 3 9 :=
  sizeCert LeafMid40p14 LeafMid40p15

private theorem LeafMid40p17 : Certified 0 50 59 0 14 3 9 :=
  timeCert 3 3 (by decide +kernel) LeafMid40p13 LeafMid40p16

private theorem LeafMid40p18 : Certified 0 50 54 15 28 3 9 :=
  leafCert (.size
(.side
(.time 3 3
(.size
(.side
(.leaf 13539387117128322590401164950406228063966277355438284) (.leaf 175075717180066070009067079683882057466122)) (.side
(.leaf 751586094325853194196385650000789708) (.leaf 9718645389909544550269194))) (.size
(.side
(.leaf 208168158216538859457510576512572516466895) (.leaf 2708618605037657198152765145356)) (.side
(.leaf 794098107797103895831871022167752911) (.leaf 39415561938122309964)))) (.leaf 169461015938456133876922424169849006588168)) (.side
(.time 3 3
(.leaf 2862120733163255438819872211144) (.leaf 3023052947715123869230507229386)) (.leaf 1992))) (by decide +kernel)

private theorem LeafMid40p19 : Certified 0 55 59 15 28 3 9 :=
  leafCert (.size
(.side
(.time 3 3
(.size
(.side
(.time 3 4
(.leaf 219057193958008890288338563950389099233487) (.leaf 224927066409994036799023759232426071556308)) (.leaf 202468427597053765384935014781689669878028)) (.side
(.time 3 4
(.leaf 835636403437220002595781797304074447) (.leaf 224501732597931339843063071791282707497167)) (.leaf 772355836357734568623604007366033676))) (.size
(.side
(.leaf 235816081382276633490541232548257337442516) (.leaf 213612696856461309012236237279368778088719)) (.side
(.leaf 235816122920651501769162260792227971203284) (.leaf 11857877496721829978177807)))) (.leaf 51604050464373128571479900435115867137515192522)) (.side
(.time 3 3
(.side
(.time 3 4
(.leaf 12160111257468496485548303) (.leaf 3266927763529176077384594227471)) (.leaf 163415069294922)) (.side
(.leaf 897944044967800448402485346798665935) (.leaf 172348601794892))) (.leaf 158879583306056))) (by decide +kernel)

private theorem LeafMid40p20 : Certified 0 50 59 15 28 3 9 :=
  timeCert 3 3 (by decide +kernel) LeafMid40p18 LeafMid40p19

private theorem LeafMid40p21 : Certified 0 50 59 0 28 3 9 :=
  sideCert LeafMid40p17 LeafMid40p20

private theorem LeafMid40p22 : Certified 0 50 59 0 28 10 16 :=
  leafCert (.side
(.time 3 3
(.size
(.side
(.time 3 3
(.size
(.side
(.leaf 3294) (.leaf 3038)) (.leaf 3294)) (.leaf 4236233676197270826249210036382)) (.time 3 3
(.size
(.side
(.leaf 2772) (.leaf 2516)) (.leaf 2767)) (.size
(.leaf 13694873536926847448645780) (.leaf 2895)))) (.side
(.leaf 3422) (.leaf 2892))) (.size
(.side
(.time 3 3
(.leaf 4473918163740063839029841887390) (.leaf 980943198)) (.time 3 3
(.size
(.leaf 3827713416009250362163754696852) (.leaf 3092)) (.leaf 3986169741037779037350842597524))) (.side
(.leaf 3742) (.leaf 3215)))) (.time 3 3
(.size
(.leaf 2440) (.leaf 2440)) (.size
(.side
(.time 3 3
(.leaf 689963272) (.leaf 2762)) (.leaf 2312)) (.leaf 2760)))) (by decide +kernel)

private theorem LeafMid40p23 : Certified 0 50 59 0 28 3 16 :=
  sizeCert LeafMid40p21 LeafMid40p22

private theorem LeafMid40p24 : Certified 0 40 59 0 28 3 16 :=
  timeCert 3 3 (by decide +kernel) LeafMid40p10 LeafMid40p23

private theorem LeafMid40p25 : Certified 0 40 59 29 56 3 16 :=
  leafCert (.time 3 3
(.size
(.leaf 104126718412806983869966723813757404840200) (.leaf 1216)) (.size
(.leaf 748835494804960098938516552712071465041846030455842766600536264) (.leaf 1864))) (by decide +kernel)

private theorem LeafMid40p26 : Certified 0 40 59 0 56 3 16 :=
  sideCert LeafMid40p24 LeafMid40p25

private theorem LeafMid40p27 : Certified 0 40 59 0 56 17 30 :=
  leafCert (.side
(.time 3 3
(.side
(.time 3 3
(.size
(.side
(.leaf 2767) (.leaf 2240)) (.leaf 2752)) (.size
(.side
(.leaf 3092) (.leaf 2560)) (.leaf 3072))) (.leaf 2112)) (.size
(.side
(.time 3 3
(.size
(.side
(.leaf 3422) (.leaf 2888)) (.leaf 3400)) (.size
(.side
(.leaf 3742) (.leaf 3215)) (.leaf 3722))) (.leaf 2760)) (.side
(.time 3 3
(.leaf 3392) (.leaf 3720)) (.leaf 2752)))) (.leaf 1856)) (by decide +kernel)

private theorem LeafMid40p28 : Certified 0 40 59 0 56 3 30 :=
  sizeCert LeafMid40p26 LeafMid40p27

theorem clear0_40_59 : Clear 0 40 59 :=
  checked 3 (by decide +kernel) LeafMid40p28

private theorem LeafMid40p30 : Certified 2 40 44 0 14 3 9 :=
  leafCert (.size
(.side
(.time 3 3
(.size
(.side
(.time 3 3
(.leaf 12160116139380319461048670) (.leaf 12485959426698324980793694)) (.time 3 3
(.leaf 10918133484168937930228052) (.leaf 11229809672038334514331988))) (.side
(.time 3 3
(.leaf 46657342579779567966) (.leaf 47810264084386414942)) (.time 3 3
(.leaf 41721396357386731860) (.leaf 42928361401119408468)))) (.size
(.side
(.leaf 13066810504091291342078302) (.leaf 11834272581845649101685076)) (.side
(.leaf 50116107093600108894) (.leaf 45234204410333102420)))) (.time 3 3
(.size
(.side
(.time 3 3
(.leaf 37037652263882457418) (.leaf 10011450522571535353905487)) (.leaf 8802513173741722671251784)) (.side
(.time 3 3
(.leaf 37037661059974955338) (.leaf 38190573768489304394)) (.leaf 33578887750061392200))) (.leaf 10615901903163666433311048))) (.side
(.time 3 3
(.side
(.leaf 47810264084386414942) (.time 3 3
(.leaf 159017024094548) (.leaf 163758667989332))) (.side
(.leaf 191177743139166) (.leaf 172554727457108))) (.time 3 3
(.leaf 145685410218312) (.leaf 589300040)))) (by decide +kernel)

private theorem LeafMid40p31 : Certified 2 45 49 0 14 3 9 :=
  leafCert (.size
(.side
(.time 3 3
(.size
(.side
(.leaf 13997116701216611449176414) (.leaf 12740967036628613530124628)) (.side
(.leaf 53574871607420649822) (.leaf 48692968924153643348))) (.size
(.side
(.leaf 14648803275852622488666462) (.leaf 13369041778850276343546206)) (.side
(.leaf 55880714616634343774) (.leaf 51088883925914747230)))) (.time 3 3
(.leaf 11522596267874638314340680) (.leaf 12127059177681952901693768))) (.side
(.time 3 3
(.side
(.leaf 204371882672478) (.leaf 185748868301140)) (.side
(.leaf 213168042803550) (.leaf 194888558707028))) (.time 3 3
(.leaf 167675676328264) (.leaf 176471735796040)))) (by decide +kernel)

private theorem LeafMid40p32 : Certified 2 40 49 0 14 3 9 :=
  timeCert 3 3 (by decide +kernel) LeafMid40p30 LeafMid40p31

private theorem LeafMid40p33 : Certified 2 40 49 15 28 3 9 :=
  leafCert (.time 3 3
(.size
(.side
(.time 3 3
(.leaf 7895818809030750790222152) (.leaf 32425966245454545224)) (.leaf 6384661534512464321839432)) (.leaf 32425975041547567432)) (.size
(.side
(.leaf 10011436687513342632264008) (.leaf 7895818809030750790222152)) (.leaf 38190582564581802312))) (by decide +kernel)

private theorem LeafMid40p34 : Certified 2 40 49 0 28 3 9 :=
  sideCert LeafMid40p32 LeafMid40p33

private theorem LeafMid40p35 : Certified 2 40 49 0 28 10 16 :=
  leafCert (.side
(.time 3 3
(.size
(.side
(.time 3 3
(.leaf 689963343) (.leaf 723517775)) (.leaf 589300040)) (.leaf 2760)) (.size
(.side
(.time 3 3
(.leaf 774897999) (.leaf 809238868)) (.leaf 673186120)) (.leaf 3080))) (.time 3 3
(.leaf 1800) (.leaf 2120))) (by decide +kernel)

private theorem LeafMid40p36 : Certified 2 40 49 0 28 3 16 :=
  sizeCert LeafMid40p34 LeafMid40p35

private theorem LeafMid40p37 : Certified 2 50 54 0 14 3 9 :=
  leafCert (.size
(.side
(.time 3 3
(.size
(.side
(.leaf 15555493028877575942308190) (.leaf 14299343364290265220645214)) (.side
(.leaf 15555497640563594369696094) (.leaf 14299347975975596453265758))) (.size
(.side
(.leaf 16159960550370908957049182) (.leaf 14903808579940589021692254)) (.side
(.leaf 61645322139668578654) (.leaf 14880201359211572028244318)))) (.time 3 3
(.size
(.side
(.time 3 3
(.leaf 12740966946556277385331028) (.leaf 13052643134426017566818644)) (.leaf 11824827758807230066983247)) (.side
(.leaf 13043198401459934677696852) (.leaf 45108102796130386252))) (.size
(.side
(.leaf 13647661311267592863744340) (.leaf 12429290668614544654336335)) (.leaf 13638223369729267011158346)))) (.side
(.time 3 3
(.side
(.leaf 59339479130454884702) (.leaf 54547648439735288158)) (.side
(.leaf 235158208250206) (.leaf 56853500245042004318))) (.time 3 3
(.leaf 49719788814557249864) (.leaf 52025631823770943816)))) (by decide +kernel)

private theorem LeafMid40p38 : Certified 2 55 59 0 14 3 9 :=
  leafCert (.size
(.side
(.time 3 3
(.size
(.side
(.leaf 17066652609238871624384862) (.leaf 15810500638808551689027934)) (.side
(.leaf 17066654915081880838078814) (.leaf 15810505250494570116415838))) (.size
(.leaf 4619998063473360330775315611998) (.leaf 17623891674073504664781150))) (.time 3 3
(.size
(.side
(.leaf 14577965202549903757148500) (.leaf 13335985033325653975105871)) (.leaf 14544910816911348690583884)) (.leaf 15149371456904588523471183))) (.side
(.time 3 3
(.side
(.leaf 248352347783518) (.leaf 60312255962772144478)) (.leaf 67229785677607993694)) (.time 3 3
(.leaf 55484396337591484746) (.leaf 57790239484245180751)))) (by decide +kernel)

private theorem LeafMid40p39 : Certified 2 50 59 0 14 3 9 :=
  timeCert 3 3 (by decide +kernel) LeafMid40p37 LeafMid40p38

private theorem LeafMid40p40 : Certified 2 50 59 15 28 3 9 :=
  leafCert (.time 3 3
(.size
(.side
(.time 3 3
(.leaf 10918133358067323726987592) (.leaf 11522598573717647528034632)) (.leaf 9406973777706028044910920)) (.leaf 43955181291523014984)) (.size
(.leaf 13033751236549915569029448) (.leaf 49719788814557249864))) (by decide +kernel)

private theorem LeafMid40p41 : Certified 2 50 59 0 28 3 9 :=
  sideCert LeafMid40p39 LeafMid40p40

private theorem LeafMid40p42 : Certified 2 50 59 0 28 10 16 :=
  leafCert (.side
(.time 3 3
(.size
(.side
(.time 3 3
(.leaf 225674884284756) (.leaf 894435668)) (.leaf 198461968351560)) (.leaf 891289928)) (.size
(.side
(.leaf 67229784990410604894) (.leaf 840958280)) (.leaf 3720))) (.time 3 3
(.leaf 639631688) (.leaf 723517768))) (by decide +kernel)

private theorem LeafMid40p43 : Certified 2 50 59 0 28 3 16 :=
  sizeCert LeafMid40p41 LeafMid40p42

private theorem LeafMid40p44 : Certified 2 40 59 0 28 3 16 :=
  timeCert 3 3 (by decide +kernel) LeafMid40p36 LeafMid40p43

private theorem LeafMid40p45 : Certified 2 40 59 29 56 3 16 :=
  leafCert (.time 3 3
(.size
(.time 3 3
(.leaf 16285065180958687560) (.leaf 22049672703992922440)) (.leaf 22049672703992922440)) (.size
(.side
(.time 3 3
(.leaf 7291355899223436202869064) (.leaf 8802515479584731884945736)) (.time 3 3
(.leaf 44530340462920) (.leaf 66520606572872))) (.leaf 33578887750061392200))) (by decide +kernel)

private theorem LeafMid40p46 : Certified 2 40 59 0 56 3 16 :=
  sideCert LeafMid40p44 LeafMid40p45

private theorem LeafMid40p47 : Certified 2 40 59 0 56 17 30 :=
  leafCert (.side
(.time 3 3
(.side
(.time 3 3
(.leaf 2760) (.leaf 3080)) (.leaf 2120)) (.size
(.side
(.time 3 3
(.leaf 3400) (.leaf 3720)) (.leaf 2760)) (.leaf 3720))) (.time 3 3
(.leaf 1224) (.leaf 1864))) (by decide +kernel)

private theorem LeafMid40p48 : Certified 2 40 59 0 56 3 30 :=
  sizeCert LeafMid40p46 LeafMid40p47

theorem clear2_40_59 : Clear 2 40 59 :=
  checked 3 (by decide +kernel) LeafMid40p48

private theorem LeafMid40p50 : Certified 3 40 44 0 14 3 9 :=
  leafCert (.size
(.side
(.time 3 3
(.size
(.side
(.time 3 3
(.leaf 678953694) (.leaf 180320552354526)) (.time 3 3
(.leaf 159704306680350) (.leaf 164789698953950))) (.side
(.time 3 3
(.leaf 678953694) (.leaf 695730910)) (.time 3 3
(.leaf 609223390) (.leaf 628622046)))) (.size
(.side
(.leaf 191177978020574) (.leaf 173585791976158)) (.side
(.leaf 729285342) (.leaf 662176478)))) (.time 3 3
(.size
(.side
(.time 3 3
(.leaf 37163793116973498708) (.leaf 38316714965177729364)) (.time 3 3
(.leaf 472384204) (.leaf 489685708))) (.side
(.time 3 3
(.leaf 540803791) (.leaf 557581012)) (.leaf 33614956267005542730))) (.size
(.side
(.leaf 40712603578609434964) (.leaf 137164313592335)) (.side
(.leaf 155306257547796) (.leaf 523240140))))) (.side
(.time 3 3
(.side
(.leaf 695730910) (.time 3 3
(.leaf 609223380) (.leaf 626000798))) (.side
(.leaf 729285918) (.leaf 662176478))) (.time 3 3
(.side
(.time 3 3
(.leaf 540803791) (.leaf 557581007)) (.leaf 488637128)) (.side
(.leaf 591135444) (.leaf 522716042))))) (by decide +kernel)

private theorem LeafMid40p51 : Certified 3 45 49 0 14 3 9 :=
  leafCert (.size
(.side
(.time 3 3
(.size
(.side
(.leaf 204372117553886) (.leaf 186779780514334)) (.side
(.leaf 779616990) (.leaf 186779931509470))) (.size
(.side
(.leaf 213168210576094) (.leaf 195576024531678)) (.side
(.leaf 813171422) (.leaf 746062558)))) (.time 3 3
(.size
(.side
(.leaf 168500397081108) (.leaf 150564713005775)) (.side
(.leaf 168500548076244) (.leaf 573571791))) (.size
(.side
(.leaf 177296590766804) (.leaf 159360807338708)) (.side
(.leaf 177296741761748) (.leaf 607912655))))) (.side
(.time 3 3
(.side
(.leaf 779617566) (.leaf 712508126)) (.side
(.leaf 3102) (.leaf 746062750))) (.time 3 3
(.side
(.leaf 642777812) (.leaf 573047692)) (.leaf 46297092955120337228)))) (by decide +kernel)

private theorem LeafMid40p52 : Certified 3 40 49 0 14 3 9 :=
  timeCert 3 3 (by decide +kernel) LeafMid40p50 LeafMid40p51

private theorem LeafMid40p53 : Certified 3 40 49 15 28 3 9 :=
  leafCert (.time 3 3
(.size
(.side
(.leaf 8500275954230542360117576) (.leaf 354419400)) (.leaf 471859912)) (.size
(.side
(.time 3 3
(.leaf 136889434636808) (.leaf 145685527659016)) (.leaf 114899302744776)) (.leaf 555745992))) (by decide +kernel)

private theorem LeafMid40p54 : Certified 3 40 49 0 28 3 9 :=
  sideCert LeafMid40p52 LeafMid40p53

private theorem LeafMid40p55 : Certified 3 40 49 0 28 10 16 :=
  leafCert (.side
(.time 3 3
(.size
(.side
(.time 3 3
(.size
(.side
(.leaf 2654) (.leaf 2388)) (.leaf 2644)) (.size
(.leaf 190490579304788) (.leaf 2772))) (.leaf 589300424)) (.side
(.leaf 2772) (.leaf 2248))) (.size
(.side
(.time 3 3
(.size
(.leaf 203684718838100) (.leaf 2964)) (.leaf 810549982)) (.leaf 673186504)) (.side
(.leaf 3092) (.leaf 2568)))) (.time 3 3
(.leaf 1800) (.leaf 2120))) (by decide +kernel)

private theorem LeafMid40p56 : Certified 3 40 49 0 28 3 16 :=
  sizeCert LeafMid40p54 LeafMid40p55

private theorem LeafMid40p57 : Certified 3 50 54 0 14 3 9 :=
  leafCert (.size
(.side
(.time 3 3
(.size
(.side
(.leaf 226362299777758) (.leaf 208770063401694)) (.side
(.leaf 226362350109406) (.leaf 208770164064990))) (.size
(.side
(.leaf 235158392799966) (.leaf 217566257087198)) (.side
(.leaf 897057502) (.leaf 829948638)))) (.time 3 3
(.size
(.side
(.leaf 13090416391753444258480468) (.leaf 172898493924052)) (.side
(.leaf 49935975615514542420) (.leaf 172554946872020))) (.size
(.side
(.leaf 199286722658836) (.leaf 181694586946260)) (.side
(.leaf 199286823322324) (.leaf 181351039894228))))) (.side
(.time 3 3
(.side
(.leaf 863503262) (.leaf 796394206)) (.side
(.leaf 897057694) (.leaf 829948830))) (.time 3 3
(.side
(.leaf 190490780631764) (.leaf 658244303)) (.side
(.leaf 760218324) (.leaf 691798740))))) (by decide +kernel)

private theorem LeafMid40p58 : Certified 3 55 59 0 14 3 9 :=
  leafCert (.size
(.side
(.time 3 3
(.size
(.side
(.leaf 248352532333278) (.leaf 230760346288862)) (.side
(.leaf 248352582664926) (.leaf 230760497283806))) (.size
(.side
(.leaf 257148977677022) (.leaf 913834910)) (.leaf 67409942856859124062))) (.time 3 3
(.size
(.side
(.leaf 55700583138548777502) (.leaf 194888726479572)) (.side
(.leaf 212480862192148) (.leaf 194888726479572))) (.size
(.side
(.leaf 221277108830942) (.leaf 203684920165076)) (.side
(.leaf 221277209494238) (.leaf 776995540))))) (.side
(.time 3 3
(.side
(.leaf 947389342) (.leaf 880280478)) (.leaf 257148625355486)) (.time 3 3
(.side
(.leaf 212480962855636) (.leaf 194888776811220)) (.leaf 58006426147762471252)))) (by decide +kernel)

private theorem LeafMid40p59 : Certified 3 50 59 0 14 3 9 :=
  timeCert 3 3 (by decide +kernel) LeafMid40p57 LeafMid40p58

private theorem LeafMid40p60 : Certified 3 50 59 15 28 3 9 :=
  leafCert (.time 3 3
(.size
(.side
(.time 3 3
(.leaf 158879667192328) (.leaf 167675760214538)) (.leaf 136889484968648)) (.leaf 167675760214536)) (.size
(.side
(.time 3 3
(.size
(.side
(.leaf 3263218779120363020191866290511) (.leaf 163415253844682)) (.side
(.leaf 47486016868467081551) (.leaf 163415304176330))) (.leaf 3419202827235857292032307888458)) (.leaf 158879717524168)) (.side
(.time 3 3
(.leaf 180869899747848) (.leaf 724042442)) (.leaf 606077832)))) (by decide +kernel)

private theorem LeafMid40p61 : Certified 3 50 59 0 28 3 9 :=
  sideCert LeafMid40p59 LeafMid40p60

private theorem LeafMid40p62 : Certified 3 50 59 0 28 10 16 :=
  leafCert (.side
(.time 3 3
(.size
(.side
(.time 3 3
(.size
(.leaf 863503070) (.leaf 3294)) (.leaf 897057502)) (.time 3 3
(.leaf 724042442) (.leaf 758121167))) (.side
(.leaf 3422) (.leaf 2888))) (.size
(.side
(.time 3 3
(.leaf 947389150) (.leaf 3742)) (.time 3 3
(.leaf 212137213165903) (.leaf 842793684))) (.side
(.leaf 3742) (.leaf 3215)))) (.time 3 3
(.leaf 2440) (.leaf 723518152))) (by decide +kernel)

private theorem LeafMid40p63 : Certified 3 50 59 0 28 3 16 :=
  sizeCert LeafMid40p61 LeafMid40p62

private theorem LeafMid40p64 : Certified 3 40 59 0 28 3 16 :=
  timeCert 3 3 (by decide +kernel) LeafMid40p56 LeafMid40p63

private theorem LeafMid40p65 : Certified 3 40 59 29 56 3 16 :=
  leafCert (.time 3 3
(.size
(.time 3 3
(.leaf 236978888) (.leaf 320864968)) (.leaf 1224)) (.size
(.leaf 8802517785440935305282056) (.leaf 1864))) (by decide +kernel)

private theorem LeafMid40p66 : Certified 3 40 59 0 56 3 16 :=
  sideCert LeafMid40p64 LeafMid40p65

private theorem LeafMid40p67 : Certified 3 40 59 0 56 17 30 :=
  leafCert (.side
(.time 3 3
(.side
(.time 3 3
(.leaf 0) (.leaf 3080)) (.leaf 2112)) (.size
(.side
(.time 3 3
(.leaf 3400) (.leaf 975176000)) (.leaf 2760)) (.leaf 0))) (.leaf 1856)) (by decide +kernel)

private theorem LeafMid40p68 : Certified 3 40 59 0 56 3 30 :=
  sizeCert LeafMid40p66 LeafMid40p67

theorem clear3_40_59 : Clear 3 40 59 :=
  checked 3 (by decide +kernel) LeafMid40p68

private theorem LeafMid40p70 : Certified 4 40 44 0 14 3 9 :=
  leafCert (.size
(.side
(.time 3 3
(.size
(.side
(.leaf 182381817889502) (.leaf 164789631845086)) (.side
(.leaf 695730910) (.leaf 164102571295454))) (.size
(.side
(.leaf 729285342) (.leaf 662176478)) (.side
(.leaf 729285342) (.leaf 662176478)))) (.time 3 3
(.size
(.side
(.leaf 38406782559678628308) (.leaf 128368304456396)) (.side
(.leaf 146166785245908) (.leaf 489161418))) (.size
(.side
(.leaf 155306475651796) (.leaf 524026575)) (.side
(.leaf 592446164) (.leaf 524026575))))) (.side
(.time 3 3
(.side
(.leaf 695730910) (.leaf 626000596)) (.side
(.leaf 2782) (.leaf 662176990))) (.time 3 3
(.side
(.leaf 557581007) (.leaf 486541000)) (.side
(.leaf 592446164) (.leaf 1996))))) (by decide +kernel)

private theorem LeafMid40p71 : Certified 4 45 49 0 14 3 9 :=
  leafCert (.size
(.side
(.time 3 3
(.size
(.side
(.leaf 779616990) (.leaf 186780132836062)) (.side
(.leaf 779616990) (.leaf 712508126))) (.size
(.side
(.leaf 813171422) (.leaf 193514775773918)) (.side
(.leaf 813171422) (.leaf 746062558)))) (.time 3 3
(.size
(.side
(.leaf 168500615185108) (.leaf 574358228)) (.side
(.leaf 642777812) (.leaf 574358223))) (.size
(.side
(.leaf 177296842425044) (.leaf 609223380)) (.side
(.leaf 676332244) (.leaf 609223380))))) (.side
(.time 3 3
(.side
(.leaf 2974) (.leaf 712508638)) (.side
(.leaf 3102) (.leaf 746063582))) (.time 3 3
(.side
(.leaf 642778324) (.leaf 2191)) (.leaf 176952975295183)))) (by decide +kernel)

private theorem LeafMid40p72 : Certified 4 40 49 0 14 3 9 :=
  timeCert 3 3 (by decide +kernel) LeafMid40p70 LeafMid40p71

private theorem LeafMid40p73 : Certified 4 40 49 15 28 3 9 :=
  leafCert (.time 3 3
(.size
(.leaf 32426001429893743048) (.leaf 1800)) (.size
(.side
(.time 3 3
(.leaf 136889652740808) (.leaf 145685611545288)) (.leaf 438305480)) (.leaf 555745992))) (by decide +kernel)

private theorem LeafMid40p74 : Certified 4 40 49 0 28 3 9 :=
  sideCert LeafMid40p72 LeafMid40p73

private theorem LeafMid40p75 : Certified 4 40 49 0 28 10 16 :=
  leafCert (.side
(.time 3 3
(.size
(.side
(.time 3 3
(.size
(.side
(.leaf 2654) (.leaf 2388)) (.leaf 0)) (.size
(.leaf 726663892) (.leaf 2772))) (.leaf 589300424)) (.leaf 0)) (.size
(.side
(.time 3 3
(.size
(.leaf 776995550) (.leaf 2964)) (.leaf 813171422)) (.leaf 673186506)) (.leaf 0))) (.time 3 3
(.leaf 1800) (.leaf 2120))) (by decide +kernel)

private theorem LeafMid40p76 : Certified 4 40 49 0 28 3 16 :=
  sizeCert LeafMid40p74 LeafMid40p75

private theorem LeafMid40p77 : Certified 4 50 54 0 14 3 9 :=
  leafCert (.size
(.side
(.time 3 3
(.size
(.side
(.leaf 226362283000542) (.leaf 208770231173854)) (.side
(.leaf 863503070) (.leaf 796394206))) (.size
(.side
(.leaf 235158644458206) (.leaf 829948638)) (.side
(.leaf 897057502) (.leaf 829949150)))) (.time 3 3
(.size
(.side
(.leaf 190490713522900) (.leaf 172898661696212)) (.side
(.leaf 190490713522900) (.leaf 659555028))) (.size
(.side
(.leaf 199286806545118) (.leaf 181694754718420)) (.side
(.leaf 199287074980564) (.leaf 693109460))))) (.side
(.time 3 3
(.side
(.leaf 863503582) (.leaf 796394718)) (.side
(.leaf 3422) (.leaf 3166))) (.time 3 3
(.side
(.leaf 726663892) (.leaf 658244820)) (.side
(.leaf 760218324) (.leaf 693109972))))) (by decide +kernel)

private theorem LeafMid40p78 : Certified 4 55 59 0 14 3 9 :=
  leafCert (.size
(.side
(.time 3 3
(.size
(.side
(.leaf 248352649773790) (.leaf 228699282080478)) (.side
(.leaf 947389150) (.leaf 880280798))) (.leaf 257148541469406)) (.time 3 3
(.size
(.side
(.leaf 213168143467230) (.leaf 194888894251732)) (.side
(.leaf 212481082917598) (.leaf 194888894251732))) (.leaf 15206060787448234294378964))) (.side
(.time 3 3
(.side
(.leaf 947389662) (.leaf 3358)) (.leaf 257148742795998)) (.time 3 3
(.side
(.leaf 810549972) (.leaf 743441620)) (.leaf 221277039100628)))) (by decide +kernel)

private theorem LeafMid40p79 : Certified 4 50 59 0 14 3 9 :=
  timeCert 3 3 (by decide +kernel) LeafMid40p77 LeafMid40p78

private theorem LeafMid40p80 : Certified 4 50 59 15 28 3 9 :=
  leafCert (.time 3 3
(.size
(.side
(.time 3 3
(.leaf 41649373604187996618) (.leaf 167813283578570)) (.leaf 136889652740808)) (.leaf 167675844100808)) (.size
(.side
(.time 3 3
(.leaf 12438753848341949906944458) (.leaf 49755835341268845004)) (.leaf 158879885296328)) (.leaf 189666076656328))) (by decide +kernel)

private theorem LeafMid40p81 : Certified 4 50 59 0 28 3 9 :=
  sideCert LeafMid40p79 LeafMid40p80

private theorem LeafMid40p82 : Certified 4 50 59 0 28 10 16 :=
  leafCert (.side
(.time 3 3
(.size
(.side
(.time 3 3
(.size
(.leaf 863503070) (.leaf 3294)) (.leaf 897057502)) (.time 3 3
(.leaf 724566735) (.leaf 758907599))) (.side
(.leaf 3422) (.leaf 2890))) (.size
(.side
(.leaf 257148608578270) (.time 3 3
(.leaf 809239247) (.leaf 844104916))) (.side
(.leaf 3742) (.leaf 3215)))) (.time 3 3
(.leaf 2440) (.leaf 723518664))) (by decide +kernel)

private theorem LeafMid40p83 : Certified 4 50 59 0 28 3 16 :=
  sizeCert LeafMid40p81 LeafMid40p82

private theorem LeafMid40p84 : Certified 4 40 59 0 28 3 16 :=
  timeCert 3 3 (by decide +kernel) LeafMid40p76 LeafMid40p83

private theorem LeafMid40p85 : Certified 4 40 59 29 56 3 16 :=
  leafCert (.time 3 3
(.size
(.leaf 320864968) (.leaf 1224)) (.size
(.leaf 128093425500872) (.leaf 1864))) (by decide +kernel)

private theorem LeafMid40p86 : Certified 4 40 59 0 56 3 16 :=
  sideCert LeafMid40p84 LeafMid40p85

private theorem LeafMid40p87 : Certified 4 40 59 0 56 17 30 :=
  leafCert (.leaf 0) (by decide +kernel)

private theorem LeafMid40p88 : Certified 4 40 59 0 56 3 30 :=
  sizeCert LeafMid40p86 LeafMid40p87

theorem clear4_40_59 : Clear 4 40 59 :=
  checked 3 (by decide +kernel) LeafMid40p88
end Erdos272.Cross.Solver
