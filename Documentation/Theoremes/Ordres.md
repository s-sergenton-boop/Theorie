# Ordres des pavages parfaits

État 119e, consolidé en transition 121. T11, T12, T13, T14.

**Statut :** énoncés présents dans les sources, validation formelle globale 119e rapportée ; ni recompilation ni nouvelle revue conceptuelle/mathématique exhaustive. Les formulations ci-dessous sont des synthèses ; consulter les signatures exactes. Les études et décisions historiques ne valent pas validation indépendante.

## Acquis et portée
Réseaux unitaires harmoniques hors deux pôles, courants non nuls de modules injectifs : coupures, support simple, rigidité/symétries, réduction des pôles feuilles ; contraintes de degrés et classification/exclusion des cas ≤8 (THEOREMES 069–084b). Network.nine_le_card_of_one_lt sans connexité/planéité. Pavages/OrderSpectrum : n=1 ou n≥9 si parfait ; simplicité à neuf via extraction ; minimum 9 par 32×33. adjoinRight et transposition : existence parfaite non triviale ssi n≥9, composée ssi n≥10, dimensions libres. Classification à neuf et ordres simples supérieurs ouverts.

## Limites et distinctions
Dimensions libres : existence parfaite non triviale ssi n≥9, composée ssi n≥10. T13 n’est acquis que pour ces bornes/spectres, pas pour la classification à neuf ni pour les carrés parfaits simples. T14 (rapport imposé) : VII validée en 132, voir BILAN-132 ; existence parfaite non triviale sous rationalité et dimensions positives, évitement fini et suite disjointe.

Le carré 112×112 d’ordre 21 est désormais certifié simple, parfait et primitif (142b, ExampleSimplicityCertificates) ; sa minimalité et son unicité ne sont pas formalisées.

## Correspondances Lean
`Network.nine_le_card_of_one_lt`, `least_nontrivial_perfect_order`, `example32x33_isSimple`, `exists_perfect_iff_nine_le`, `exists_perfect_composite_iff_ten_le`.

Modules structurants : [Reseaux/NineEdges.lean](../../Reseaux/NineEdges.lean), [Pavages/OrderSpectrum.lean](../../Pavages/OrderSpectrum.lean), [Pavages/Example32x33.lean](../../Pavages/Example32x33.lean), [Pavages/Example112x112.lean](../../Pavages/Example112x112.lean).

## Provenance et lectures
B02 §5 et (9.45), B03, B04, B22, B23. Voir [BIBLIOGRAPHIE.md](../../BIBLIOGRAPHIE.md) (degrés de lecture rapportés). [ETUDE-068](../ETUDES/ETUDE-068.md) ; [ETUDE-085](../ETUDES/ETUDE-085.md).

## Notices détaillées (extraits datés)

Les extraits suivants sont des témoignages documentaires historiques sélectionnés ; leur état de livraison ou validation locale est celui de leur rédaction, remplacé par l’état global 119e rapporté. Les énoncés exacts et leurs preuves restent dans Lean. Les propositions restent des propositions ; les correctifs et confirmations complets sont accessibles dans le registre archivé.

### Extrait L625–733

#### 069 · II.1 · Coupures
Orientation II approuvée après 068. Orientation I déjà validée dans la portée du bilan 067, compléments différés.
Reseaux/Cuts.lean. Pour S ⊆ V, cutEdges retient les indices dont une seule extrémité est dans S. cutSign est le courant de l’indicatrice, positif à la sortie. mem_cutEdges, cutSign_eq_zero_of_notMem, abs_cutSign_of_mem et cutEdges_nonempty_of_reaches traitent le support. cut_flux_eq_sum_divergence applique sum_current_mul_flow à l’indicatrice de S. cut_flux_eq_zero suppose la divergence du flot nulle sur S. abs_flow_eq_of_cut_pair en déduit l’égalité des modules si la coupure est une paire. three_le_card_cutEdges_of_flow exclut aussi le singleton sous non-nullité et impose au moins trois indices dès que la coupure est non vide, à modules non nuls distincts sur celle-ci. three_le_card_cutEdges_of_current spécialise par incidence_current_divergence, avec un chemin traversant et les hypothèses globales sur les courants. Aucun résultat de planéité ou de simplicité. La borne 9 reste sur papier.

Validation 069 réussie par Verifier.sh --audit, 65 modules, 497 déclarations auditées.


#### 070 · II.2a · Support simple
Network.edgePair envoie un indice sur la paire non ordonnée de ses extrémités. abs_current_eq_of_edgePair_eq (cas direct ou inversé) puis edgePair_injective_of_abs_current. loopless_of_current_ne_zero exclut les boucles. Sous absence de boucles, simpleSupport reprend Adj et simpleSupport_reachable identifie les clôtures réflexives transitives. supportEdge est surjective, même avec parallèles. supportEdgeEquiv ajoute l’injectivité de edgePair. Application Tiling.levelSupport, levelSupport_reaches_bottom, level_edgePair_injective et card_levelSupport_edgeSet. Sous IsPerfect, Nat.card du type des arêtes vaut n, y compris à l’ordre 1. Transport des sommes sur les voisins et minimalité restent à établir.
070 validée, 67 modules et 510 déclarations auditées, axiomes usuels uniquement.


#### 071b · II.2b · Sommes sur les voisins
071 interrompue au contrôle préalable, simplification récursive dans card_singleton_cut_eq_degree. 071b réécrit explicitement les deux cardinaux en sommes de 1 et retire deux tactiques change inutiles.
Reseaux/NeighborSums. Network.mem_singleton_cut_iff identifie les indices incidents hors boucles. sum_singleton_cut_eq_sum_neighbors réindexe une somme à valeurs dans un monoïde commutatif additif. L’autre extrémité est un voisin, chaque voisin donne une arête et l’injectivité de edgePair interdit deux antécédents. card_singleton_cut_eq_degree applique le résultat au poids constant 1. divergence_eq_sum_neighbors applique le bilan de 069 à {x}. Le signe inverse la différence pour les arêtes entrantes. laplacian_mulVec_eq_support identifie l’action sur tout potentiel réel à celle du lapMatrix de Mathlib par développement de la somme.
Pavages/LevelNeighbors. Tiling.levelSupport_harmonic et three_le_levelSupport_degree pour un pavage parfait à chaque niveau v avec 0 < v.val < H. La coupure est non vide par accessibilité du bas, puis la borne de 069 donne au moins trois voisins distincts. Aucune conclusion sur les pôles ni sur la simplicité géométrique.
071b validée, 69 modules et 517 déclarations auditées, axiomes usuels uniquement.


#### 072b · II.3 · Symétries du support
072 arrêtée avant installation. Dans la preuve des valeurs au bord pour les pôles échangés, 072b réécrit explicitement x au lieu de substituer un pôle. Énoncés inchangés.
Reseaux/SupportSymmetry. Network.current_eq_of_harmonic_boundary (sans hypothèse de connexité, boucles et parallèles admises) découle des deux inégalités de minimisation et du critère d’égalité pour les courants. Sous absence de boucles et injectivité de edgePair, divergence_comp_supportIso réindexe la somme sur les voisins. current_comp_supportIso compare le potentiel u harmonique hors de {a,b} avec u ∘ σ si les pôles sont fixés et avec u(a)+u(b)−u ∘ σ s’ils sont échangés. Ces potentiels ont les mêmes données au bord et sont harmoniques à l’intérieur. Sur les extrémités transportées, les différences signées sont donc conservées ou opposées. edgePair_fixed_of_supportIso exige l’injectivité des modules des courants, qui entraîne celle de edgePair. Chaque paire image est une arête, de même chute absolue, donc la même paire.
Pavages/LevelSymmetry. Tiling.levelSupport_edge_fixed applique ce résultat à toute paire adjacente du support des niveaux d’un pavage parfait. Ni identité sur les sommets ni classification des graphes ni minimalité ne sont affirmées.
072b validée, 71 modules et 522 déclarations auditées, axiomes usuels uniquement.


#### 073 · II.4a · Réduction électrique d’un pôle feuille
Reseaux/LeafReduction. abs_current_injective_restrictEdges hérite de l’injectivité sur les indices restants. divergence_restrictEdges_of_incident conserve la divergence aux sommets dont toutes les arêtes incidentes sont retenues. divergence_erase_singleton_cut annule le flux au sommet d’une coupure singleton réduite à e après retrait de e, même en présence de boucles. harmonic_erase_pole_edge remplace a par le voisin x, à potentiel inchangé. pole_values_ne_of_current_ne_zero compare avec le potentiel constant par 072b. Deux valeurs de bord égales forceraient tous les courants à zéro, même sur les composantes sans bord. pole_values_ne_after_erase applique ce résultat à une arête restante.
exists_restriction_of_pole_degree_one suppose un réseau fini sans boucle, m>1, harmonique hors de {a,b}, courants non nuls de modules deux à deux distincts et degré 1 en a dans le support simple. La coupure de a contient une seule arête par 071b. Il existe x distinct de b avec u(x) ≠ u(b) et une restriction à m−1 arêtes harmonique hors de {x,b}, avec les mêmes conditions sur les courants. Le type des sommets reste V. Pas de conclusion de connexité ni de réalisation géométrique. Pour exclure les feuilles par minimalité parmi les réseaux de 2 à 8 arêtes, traiter aussi m=2 et les sommets isolés.
073 validée, 72 modules et 529 déclarations auditées, axiomes usuels uniquement.


#### 074 · II.4b · Sommets incidents et descente sur le nombre d’arêtes
Reseaux/PoleDegrees. exists_interior_mem_support : si deux indices au moins ont leurs paires non ordonnées toutes distinctes et qu’il n’y a pas de boucle, il existe un sommet incident hors de la paire des pôles. Sinon toute arête serait la même paire. three_le_degree_of_mem_support : en un sommet incident de divergence nulle, la coupure non vide de 069 et le transfert de 071b donnent degré ≥3 sous non-nullité et injectivité des modules. three_le_card_of_one_lt exclut ainsi le cas m=2 pour un potentiel harmonique hors des pôles. Aucun de ces arguments ne suppose la connexité.
pole_divergence_ne_zero : un courant non nul force une divergence non nulle au premier pôle, sinon appliquer le lemme de 073 à la paire (b,b). two_le_pole_degree_or_restrict : le premier pôle a donc degré positif, et s’il a degré 1, 073 donne une restriction de cardinal m−1 encore supérieur à 1.
exists_network_with_pole_degrees_ge_two : parmi tous les réseaux admissibles avec même V, même potentiel et plus d’une arête, minimiser m par Nat.find. Les indices d’arêtes varient dans le même univers, les pôles peuvent changer. Le lemme précédent, appliqué dans les deux ordres, impose degré ≥2 à chacun des nouveaux pôles. Le résultat donne un témoin de taille au plus égale à la taille initiale. Il ne garantit ni inclusion dans le réseau initial ni réalisation géométrique. Les isolés restent possibles. Pour la suite compter uniquement les sommets de SimpleGraph.support.
074 validée, 73 modules et 535 déclarations auditées, axiomes usuels uniquement.


#### 075b · II.4c · Décompte sur le support
075 interrompue au contrôle préalable. 075b explicite la fonction de degré dans les trois applications de Finset.add_sum_erase pour résoudre l’instance de finitude du voisinage après fixation du sommet. Énoncés inchangés.
Reseaux/InteriorCount. activeInterior H a b est le support de H privé des deux pôles. mem_activeInterior, two_le_card_activeInterior (un sommet intérieur de degré ≥3 a au moins un voisin intérieur), sum_degrees_activeInterior (poignées de main sur le support), three_mul_card_le_degree_sum. Network.pole_degree_sum utilise la bijection supportEdgeEquiv de 070. Network.activeInterior_bounds suppose réseau sans boucle, pôles distincts de degré ≥2, m>1, potentiel harmonique hors pôles et courants non nuls de modules distincts. Pour k sommets intérieurs incidents, k≥2 et 3k+4≤2m. Si m≤8 alors k≤4. Si de plus k=4, m=8, les pôles ont degré 2 et les quatre degrés intérieurs valent 3 (isoler chaque terme dans la somme).
Network.five_le_card_of_one_lt applique 074, puis la borne au témoin et transfère 5≤m au réseau initial. Pavages/OrderLowerBound, Tiling.five_le_order_of_perfect : pour T.IsPerfect et 1<n, 5≤n. Aucun postulat de simplicité géométrique ou de planéité. La borne sur k porte sur le témoin réduit. Les ordres 5 à 8 restent à exclure.
075b validée, 75 modules et 544 déclarations auditées, axiomes usuels uniquement.


#### 076 · II.5a · Transposition de jumeaux et exclusion de k=2
Reseaux/TwinSymmetry. swap_adj_of_twins puis twinSwap pour un graphe simple quelconque. Les adjacences vers tout sommet extérieur à la paire coïncident, donc échanger ces deux sommets conserve toutes les arêtes. Network.adj_pair_fixed reformule 072b sur les paires adjacentes. Network.eq_of_interior_twins : si les modules des courants sont distincts et si le potentiel est harmonique hors des pôles, deux jumeaux intérieurs ayant un voisin hors de leur paire doivent coïncider. La transposition fixe les pôles et ce voisin, et la rigidité fixe l’arête qui les relie au voisin.
neighbors_of_two_interior : avec deux intérieurs incidents x,y, tout voisin de x appartient à {a,b,y}. Si le degré vaut au moins trois, le voisinage est exactement cet ensemble. Idem pour y. Network.card_activeInterior_ne_two utilise cette symétrie, avec a comme voisin extérieur commun. Les isolés sont fixes. Network.seven_le_card_of_one_lt applique la réduction de 074, 075b puis k≠2. Il reste k≥3 et 2m≥13, donc m≥7. La borne remonte au réseau initial.
Pavages/LevelOrderBounds : Tiling.level_harmonic_off_poles et level_current_ne_zero valent pour tout pavage, level_abs_current_injective exige IsPerfect. Tiling.seven_le_order_of_perfect exclut les ordres 2 à 6 sous 1<n et IsPerfect. Les ordres 7 et 8 restent à traiter.
076 validée, 77 modules et 555 déclarations auditées, axiomes usuels uniquement.


#### 077 · II.5b · Adjacences nécessaires pour trois intérieurs incidents
Reseaux/ThreeInterior, étude 068 §4 et jumeaux de 076 (B22). Avec activeInterior H a b = {x,y,z}, support_cases_three limite les sommets incidents à a,b,x,y,z. Les isolés restent autorisés. neighbors_of_three_candidates donne le voisinage exact dès que le degré vaut au moins trois et que trois candidats suffisent. En particulier adj_pole_of_three_interior impose que x touche au moins un pôle, car s’il manque a, ses voisins sont exactement b,y,z.
Pour un réseau fini sans boucles, harmonique hors des pôles, à courants non nuls de modules injectifs, Network.degree_of_activeInterior donne le degré minimal trois sur les intérieurs incidents. Network.adj_of_three_interior impose xy si x≠y. Sinon x et y auraient chacun pour voisinage {a,b,z}, jumeaux avec voisin extérieur a. Pour trois intérieurs distincts, permutation des arguments donne le triangle. Network.distinct_pole_adjacencies exclut la coïncidence des deux adjacences polaires de x et de y, car ces jumeaux auraient z comme voisin extérieur commun.
Ces lemmes sont paramétrés par une présentation de l’ensemble intérieur. La mise en ordre des trois types puis l’automorphisme qui échange aussi les pôles restent à formaliser. Aucune hypothèse de non-adjacence des pôles. Aucun renforcement de la borne d’ordre à cette étape.
077 validée, 78 modules et 561 déclarations auditées, axiomes usuels uniquement.


#### 078 · II.5c · Deux transpositions simultanées
Reseaux/DoubleSwap. Pour un graphe simple quelconque, doubleSwap_row vérifie une ligne de la relation d’adjacence. exists_doubleSwap_iso construit un automorphisme échangeant a,b et x,y, fixant tout autre sommet. Les deux ensembles sont disjoints. Chacune des paires a les mêmes voisins hors des quatre sommets. Les adjacences ax et by coïncident, de même pour ay et bx. Les arêtes ab et xy sont libres. Les deux éléments d’une même paire peuvent même coïncider dans le lemme général.
Network.no_pole_doubleSwap exclut cette configuration quand a,b sont les pôles distincts et ax,by des arêtes. Hypothèses électriques de adj_pair_fixed (072b et 076), harmonicité hors des pôles et injectivité des modules des courants. La paire {a,x} devrait égaler {b,y}, impossible car b diffère de a et de x. Aucune hypothèse de non-nullité des courants à ce stade. Variante de la preuve 068 §4 utilisant une arête polaire déplacée. L’application au triangle nécessite encore de choisir les sommets selon leurs incidences polaires.
078 validée, 79 modules et 564 déclarations auditées, axiomes usuels uniquement.


#### 079 · II.5d · Exclusion de trois intérieurs incidents et borne de huit pièces
Reseaux/TriangleExclusion. order_three_patterns ordonne trois éléments dont les profils pour deux prédicats sont non vides et distincts. La preuve distingue les trois profils admissibles pour chaque élément. Les répétitions sont impossibles, les six permutations restantes donnent les témoins.
Network.card_activeInterior_ne_three pour réseau fini sans boucles, pôles distincts, potentiel harmonique ailleurs et courants non nuls de modules injectifs. Par 077, les trois intérieurs incidents forment un triangle. On les nomme p,q,r selon leurs voisins polaires respectifs {a}, {b}, {a,b}. Hors de a,b,p,q, le seul sommet incident est r, adjacent aux quatre. Les isolés ne perturbent pas la double transposition. Par 078 elle échange ax et by (ici x=p, y=q), contradiction. Aucune hypothèse sur ab.
Network.eight_le_card_of_one_lt applique 074 au réseau initial de plus d’une arête, sans exiger les pôles initiaux distincts. Dans le témoin réduit k≥2, k≠2 (076) et k≠3, donc 2m≥3k+4≥16. Le témoin a au plus autant d’arêtes que le réseau initial.
Pavages/EightPieces. Tiling.eight_le_order_of_perfect sous IsPerfect et 1<n, via le réseau des niveaux. L’ordre huit reste ouvert. Pour l’exclure, il suffit désormais de traiter k=4 et m=8 dans le réseau réduit. Voir 068 §4.
079 validée, 81 modules et 568 déclarations auditées, axiomes usuels uniquement.


#### 080 · II.5e · Coupure des pôles adjacents
Reseaux/PoleCut. Application du cas ab de l’étude 068 §4 à la coupure de 069. Network.mem_compl_pair_cut et mem_both_pole_cuts décrivent les arêtes incidentes à exactement un ou aux deux sommets distincts dans un réseau sans boucle, arêtes parallèles admises. Sous injectivité des paires non ordonnées et adjacence de a et b, card_compl_pair_cut_add_two donne |δ(V ∖ {a,b})| + 2 = deg(a) + deg(b). On enlève l’unique arête commune aux deux coupures individuelles. Les ensembles restants sont disjoints et leur réunion est la coupure cherchée.
Network.not_adj_degree_two_poles. Si les deux pôles de degré deux étaient adjacents, la coupure aurait exactement deux arêtes. Or le complément des pôles est équilibré par harmonicité. Avec courants non nuls de modules injectifs, three_le_card_cutEdges_of_flow impose au moins trois arêtes à toute coupure équilibrée non vide. La preuve autorise des sommets isolés.
Network.small_reduced_structure réunit les contraintes de 075b, 076, 079 et 080. Pour deux pôles distincts de degré au moins deux, 1<m≤8 et les hypothèses électriques précédentes, on obtient m=8, k=4, deux pôles non adjacents de degré deux et quatre intérieurs incidents de degré trois. La classification des adjacences intérieures reste à faire.
080 validée, 82 modules et 573 déclarations auditées, axiomes usuels uniquement.


#### 081 · II.5f · Quatre arêtes intérieures
Reseaux/FourInterior. Étude 068 §4, décompte dans un SimpleGraph fini sans hypothèse électrique. nat_adj_comm et nat_adj_self pour la matrice d’adjacence naturelle de Mathlib. degree_eq_sum_adj_support somme une ligne sur les sommets incidents, les sommets isolés étant exclus du support. degree_eq_poles_add_interior sépare deux pôles distincts de degré positif. degree_eq_four_interior développe la ligne pour quatre intérieurs incidents distincts dans un ordre fixé.
four_interior_edge_sum suppose deux pôles distincts non adjacents de degré deux et quatre intérieurs incidents de degré trois. Les quatre lignes intérieures totalisent 12, dont 4 pour les adjacences polaires, comptées par les deux lignes des pôles. Les entrées intérieures symétriques comptent deux fois chacune des six paires possibles. Leur somme au-dessus de la diagonale vaut donc 4. exists_four_interior_edge_sum fournit les quatre sommets et cette identité à partir du cardinal. Les deux entrées nulles restent à classer. Sources Mathlib verrouillées consultées : Combinatorics/SimpleGraph/AdjMatrix.lean (adjMatrix_apply) et Data/Finset/Card.lean (card_eq_four).
081 validée, 83 modules et 580 déclarations auditées, axiomes usuels uniquement.


#### 082 · II.5g · Classification du graphe intérieur
Reseaux/FourShapes. Étude 068 §4, après le décompte 081. exists_first_nonedge réordonne les quatre sommets pour que xy soit absent. Si toutes les paires étaient présentes, la somme des six entrées au-dessus de la diagonale serait 6 au lieu de 4. one_missing_of_five formalise le fait que cinq indicatrices de somme quatre ont exactement un terme nul. Après réordonnancement, four_interior_edge_sum s’applique de nouveau, ce qui évite de devoir transporter la somme sous permutation.
four_interior_shapes. Dans un graphe simple fini, deux pôles distincts non adjacents de degré deux et quatre sommets intérieurs incidents de degré trois imposent l’une des configurations suivantes, à renommage près. Les témoins x,y,z,w sont distincts et forment activeInterior. Si xy et zw sont les paires absentes, les quatre arêtes xz,xw,yz,yw forment le cycle x-z-y-w-x. Si xy et xz sont absentes, les arêtes xw,yz,yw,zw forment un triangle y-z-w avec x pendant en w. Toutes les adjacences intérieures positives et négatives sont données dans la conclusion. Aucun choix canonique, aucune hypothèse de planéité. Les adjacences aux pôles et les contradictions électriques restent à traiter.
082 validée, 84 modules et 583 déclarations auditées, axiomes usuels uniquement.


#### 083 · II.5h · Incidences polaires des deux configurations
Reseaux/FourPoleIncidence, étude 068 §4. adj_alternative_of_sum_one, adj_both_of_sum_two et adj_neither_of_sum_zero convertissent une somme de deux entrées de la matrice d’adjacence naturelle en conditions sur les adjacences. four_pole_counts utilise degree_eq_four_interior de 081 et la symétrie de la matrice. Il sépare, pour chacun des quatre sommets, les deux entrées polaires des trois autres entrées intérieures et donne le décompte des voisins du premier pôle.
Sous les hypothèses de 082 avec l’ordre x,y,z,w des témoins, cycle_pole_incidences impose un unique voisin polaire par sommet du cycle. Dans le cas du triangle yzw et de la feuille x reliée à w, pendant_pole_incidences établit que x touche les deux pôles et w aucun. Chacun de y et z touche exactement un pôle. Puisque le pôle a est de degré deux et touche déjà x, il touche exactement un des sommets y et z. La conclusion distingue les deux attributions possibles aux pôles a et b.
Graphes simples finis, présence éventuelle d’isolés, aucune hypothèse électrique supplémentaire. Les contradictions de rigidité attendues doivent encore être prouvées.
083 validée, 85 modules et 589 déclarations auditées, axiomes usuels uniquement.


#### 084b · Fin de l’orientation II · Borne des réseaux et spectre des ordres
084 interrompue au contrôle groupé avant installation par épuisement du budget de calcul. 084b remplace deux recherches propositionnelles par insert_comm et pair_comm (Mathlib/Data/Finset/Insert.lean) et actualise trois références à Set.mem_ofPred_eq. Étude 068 §§4–7, B02 et B21. La preuve utilise les résultats 069–083, sans énumération externe, planéité, intégralité, normalisation ou hypothèse de connexité.
##### Reseaux/NineEdges
pair_four_bits et same_other_pole. Sur le cycle, le pôle a touche deux des quatre sommets. On peut les grouper en deux paires de même incidence à a, donc aussi à b par 083. Chacune des trois doubles transpositions conserve le cycle, y compris celle des deux paires opposées. Network.no_interior_doubleSwap utilise exists_doubleSwap_iso et adj_pair_fixed. Les pôles restent fixes, une arête polaire est déplacée. outside_four tient compte des isolés.
Network.no_small_reduced traite aussi le triangle yzw avec x pendant. On échange y et z en même temps que les pôles. x touche les deux pôles et w aucun. L’obstruction no_pole_doubleSwap de 078 s’applique dans les deux orientations. Network.nine_le_card_of_one_lt remonte du témoin réduit au réseau initial. Pour un réseau fini unitaire harmonique hors de deux pôles et à courants non nuls de modules injectifs, plus d’une arête implique au moins neuf. Les conditions sur les courants interdisent boucles et parallèles. Aucune hypothèse de positivité des courants orientés.
##### Pavages/OrderSpectrum
Tiling.nine_le_order_of_perfect et order_eq_one_or_nine_le transfèrent par le réseau des niveaux. least_nontrivial_perfect_order utilise example32x33 pour certifier le minimum 9. L’ordre 1 reste admis par IsPerfect.
Square.rebase et lemmes de transport rebase_carrier et rebase_interior. Tiling.extract_rectangle extrait toute sous-famille de réunion rectangulaire de dimensions positives. Translation et réindexation par une équivalence, avec conservation des côtés. Tiling.ten_le_order_of_perfect_composite applique la borne au sous-pavage parfait strict de plus d’une pièce. Tiling.simple_of_perfect_order_nine et example32x33_isSimple. Aucun recours à 025.
Tiling.adjoinRight accole un carré de côté H au rectangle W × H et donne un pavage de (W+H) × H. adjoinRight_perfect conserve la perfection si W<H car chaque ancien côté est ≤W. adjoinRight_composite exhibe la famille initiale, si 1<n. exists_tall_perfect itère l’adjonction suivie d’une transposition pour obtenir W<H à chaque ordre 9+k. Pour composer à l’ordre 10+k on effectue la dernière adjonction sans transposer.

## Accès aux détails historiques
Les énoncés détaillés, hypothèses, noms de lemmes, tentatives et correctifs sont conservés sans perte dans le registre original (archive locale : `Archives/Avant-transition-01/THEOREMES.md`). Les numéros de ligne suivants désignent ce fichier figé. Les intitulés « candidat » ou « à confirmer » sont des états passés, non l’état 119e.

- L621 : 068 · T13 et T14, étude uniquement
- L625 : 069 · II.1 · Coupures
- L632 : 070 · II.2a · Support simple
- L637 : 071b · II.2b · Sommes sur les voisins
- L644 : 072b · II.3 · Symétries du support
- L651 : 073 · II.4a · Réduction électrique d’un pôle feuille
- L657 : 074 · II.4b · Sommets incidents et descente sur le nombre d’arêtes
- L664 : 075b · II.4c · Décompte sur le support
- L671 : 076 · II.5a · Transposition de jumeaux et exclusion de k=2
- L678 : 077 · II.5b · Adjacences nécessaires pour trois intérieurs incidents
- L685 : 078 · II.5c · Deux transpositions simultanées
- L691 : 079 · II.5d · Exclusion de trois intérieurs incidents et borne de huit pièces
- L699 : 080 · II.5e · Coupure des pôles adjacents
- L706 : 081 · II.5f · Quatre arêtes intérieures
- L712 : 082 · II.5g · Classification du graphe intérieur
- L718 : 083 · II.5h · Incidences polaires des deux configurations
- L725 : 084b · Fin de l’orientation II · Borne des réseaux et spectre des ordres
- L740 : 085 — Étude comparative, aucun nouveau résultat Lean
- L744 : 086 — Démonstrations sur papier, non formalisées
- L849 : 084b · Orientation II achevée

## 129 — validé en 129c
Grille ordinaire et équivalence de pavabilité ordinaire avec rapport rationnel (dimensions positives) ; évitement fini équivalent à suite de pavages parfaits non triviaux à ensembles de tailles disjoints ; transfert de l’évitement du carré unité vers tout rectangle de rapport rationnel. Ne pas confondre l’équivalence conditionnelle pour la perfection avec T14 acquis. Récurrence des rectangles larges et arithmétique préparatoires. Voir [ETUDE-129](../ETUDES/ETUDE-129.md).

## 130 — validé en 130a
Famille de rectangles parfaits entiers de rapport arbitrairement grand, côtés entiers strictement inférieurs à la hauteur, tout diviseur commun des dimensions divise 9. Certificat du motif rotor-stator (15 carrés et 6 rectangles) ; séparation des tailles, subdivision et évitement restent à établir. Voir [ETUDE-130](../ETUDES/ETUDE-130.md).

## 131 — validé en 131b
Perfection du rotor-stator (15+6N pièces pour rectangle auxiliaire d’ordre N), évitement unitaire et T14 inconditionnel sous W,H>0 ; suite disjointe évitant aussi un Finset prescrit. Ne pas confondre avec une caractérisation des ordres à rapport fixé ni un résultat de simplicité. Voir [ETUDE-131](../ETUDES/ETUDE-131.md).

Énoncés finaux : `unitSquare_perfectAvoidance`, `t14_perfectAvoidance_iff`, `t14_exists_nontrivial_perfect_iff`, `t14_disjoint_sequence_iff`, `t14_disjoint_sequence_avoiding` dans `Pavages/RationalPerfectExistence.lean`.

## VIII.5 — validé en 144a
Famille large d’ordre 3n+4, parfaite ssi n≥2 ; pas de spectre à rapport fixé. Voir ETUDE-144.
