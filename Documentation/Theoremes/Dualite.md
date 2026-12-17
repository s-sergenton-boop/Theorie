# Dualité algébrique et géométrique

État 126a, consolidé en transition 121 et complété par VI. T03, T07, T10 (partiel).

**Statut :** énoncés présents dans les sources, validation formelle globale 126a rapportée ; ni recompilation ni nouvelle revue conceptuelle/mathématique exhaustive. Les formulations ci-dessous sont des synthèses ; consulter les signatures exactes. Les études et décisions historiques ne valent pas validation indépendante.

## Acquis et portée
IncidenceSpaces : potentiels par composante ≃ ker Aᵀ, rang A=v−k et dimensions cycle/coupure sur tout corps. IncidenceDuality : supplémentarité orthogonale réelle ; IncidenceOrthogonal=ABᵀ=0 sur ℤ, transport coefficients ; IsIncidenceDual ajoute connexité non vide et |V|+|U|=|E|+2 ; symétrie, ker A=im Bᵀ et réciproque sur tout corps. TreeDuality : restriction des flots supportés, arbres via accès et cardinal, circulation supportée sur arbre nulle, arbres complémentaires, égalité nombres et cofacteurs entiers. Biggs §3 ; ETUDE-093 et BILAN-097. Pas de plongement.

### V (098b–112b)
PolarEdgeCompletion et PolarTreeDuality : Option E, complémentation arbres/forêts, déterminants croisés. 101–107 quadrants, coins, rayons, extrémités ; h0+v0+c=N+3. CrossingGeometry 109, SplitComponents/SplitNetwork 110b : scission horizontale à tous les croisements, coupures (c,l), successeur min, affectation unique, support union, h=h0+c, réseau connecté, pôles uniques, projection. SplitIncidence/SplitDuality 111c : ABᵀ=uvᵀ, colonnes extérieures u et −v, IsIncidenceDual, déterminants croisés. SplitApplications 112b : circulation, Kirchhoff, flux ±W, énergie, C=W/H, R=H/W, τ(G)=F(D), F(G)=τ(D), projection injective sans croisement. BILAN-113, ETUDE-108. 112b : 936 déclarations, 114 modules. Pas de plongement ni reconstruction.

## Limites et distinctions
La dualité d’incidence est définie algébriquement, sans plongement. La reconstruction VI est engagée en 122, noyau validé en 122b. La récupération des réseaux initiaux n’est pas prouvée.

## VI — 122b validé (compilation locale par l’utilisateur)
Accord direct de l’utilisateur après 121. Voir [étude 122](../ETUDES/ETUDE-122.md). PolarCrossIncidence : identité croisée des incidences et gradients. PolarPotentials : existence du potentiel commun, flux et conductances réciproques. PolarThresholdCounting : cardinal exact des pièces semi-ouvertes par seuils. HalfOpenCertificate : passage à Tiling fermé. PolarReconstruction : reconstruction sur les arêtes actives, critère de perfection par injectivité des modules, existence de Tiling de hauteur 1. Hypothèses exactes et preuves dans l’étude et les sources ; 41 nouvelles déclarations incluses dans l’audit global réussi (1470). État de validation du noyau : 122b. La caractérisation à dimensions et ordre fixés a été ajoutée en 124a (ci-dessous) ; pas de récupération générale des réseaux initiaux.

## Correspondances Lean
`Network.IsIncidenceDual`, `split_incidence_product`, `split_incidence_boundary`, `completed_geometric_duality`, `split_conductance_eq`, `split_resistance_eq`, `split_dual_tree_counts`.

Modules structurants : [Reseaux/IncidenceSpaces.lean](../../Reseaux/IncidenceSpaces.lean), [Reseaux/IncidenceDuality.lean](../../Reseaux/IncidenceDuality.lean), [Reseaux/TreeDuality.lean](../../Reseaux/TreeDuality.lean), [Reseaux/PolarEdgeCompletion.lean](../../Reseaux/PolarEdgeCompletion.lean), [Pavages/SplitIncidence.lean](../../Pavages/SplitIncidence.lean), [Pavages/SplitDuality.lean](../../Pavages/SplitDuality.lean), [Pavages/SplitApplications.lean](../../Pavages/SplitApplications.lean).

## Provenance et lectures
B08 §§3–5, B02 §§3–4. Voir [BIBLIOGRAPHIE.md](../../BIBLIOGRAPHIE.md) (degrés de lecture rapportés). [ETUDE-093](../ETUDES/ETUDE-093.md) ; [ETUDE-100](../ETUDES/ETUDE-100.md) ; [ETUDE-108](../ETUDES/ETUDE-108.md) ; [BILAN-097](../BILANS/BILAN-097.md) ; [BILAN-113](../BILANS/BILAN-113.md).

## Notices détaillées (extraits datés)

Les extraits suivants sont des témoignages documentaires historiques sélectionnés ; leur état de livraison ou validation locale est celui de leur rédaction, remplacé par l’état global 119e rapporté. Les énoncés exacts et leurs preuves restent dans Lean. Les propositions restent des propositions ; les correctifs et confirmations complets sont accessibles dans le registre archivé.

### Extrait L908–916

#### 094c — IV.1a–b, rang et espaces
Candidat IncidenceSpaces compilé isolément ; audit global 094c à confirmer sur journal. Support simple auxiliaire sans boucles (accessibilité conservée), quotient ConnectedComponent Mathlib, équivalence linéaire potentiels par composante/noyau Aᵀ ; rang de A et dimensions ker A/im Aᵀ sur tout corps, sommets isolés compris. Somme directe réelle et dualité IV.2 à suivre. 091c reste la dernière validation globale confirmée.


#### 095b — IV.1b–IV.2, candidat isolé conforme
095 a échoué sur deux noms d’API ; correction de mem_bot (anneau explicite) et cardinal des composantes par subsingleton et non-vacuité. Aucun changement d’énoncé.
IncidenceDuality.lean : 14 déclarations, notamment finrank_cycleSpace_add_cutSpace, cutSpace_orthogonal_cycleSpace, cycleSpace_isCompl_cutSpace, IncidenceOrthogonal.mul_eq_zero/cutSpace_le_cycleSpace, incidence_rank_sum_iff, IsIncidenceDual.rank_sum/cutSpace_eq_cycleSpace/cycleSpace_eq_cutSpace. Preuves par Thomson, rang-noyau, transport entier des coefficients et inclusion de sous-espaces de même dimension. Voir source pour signatures. Audit global attendu ; aucune application géométrique ni complémentarité des arbres encore validée.

### Extrait L963–975

#### 094c — IV.1a–b validées
IncidenceSpaces : support de connexité sans boucles (accessibilité conservée) ; quotient ConnectedComponent Mathlib ; équivalence linéaire potentiels par composante/noyau Aᵀ. Sur tout corps, rang |V|−k et dimensions des espaces ker A et im Aᵀ, avec isolés et boucles. 094 et 094b échecs techniques résolus. Reste somme directe réelle et IV.2–IV.3.



#### 095b — IV.1b et IV.2
IncidenceDuality : somme directe orthogonale réelle, somme des dimensions sur tout corps ; IncidenceOrthogonal sur ℤ, IsIncidenceDual avec connexité et cardinaux complémentaires, symétrie, changement de coefficients, égalités ker A=im Bᵀ et ker B=im Aᵀ sur tout corps. Candidat isolé compilé et audité, validation globale 095b à confirmer. Prochaine étape IV.3, arbres couvrants complémentaires. 094c reste la dernière validation globale confirmée.


#### 096c — IV.3a–b, candidat isolé conforme
096b : échec isolé de la réécriture Finset.sum_subtype ; aucune source permanente installée. 096c : correction locale avec Finset.sum_coe_sort et calcul explicite, sans changement des énoncés. TreeDuality.lean : 9 déclarations. incidence_mulVec_restrict_of_support, reaches_root_of_constant_potentials (potentiels rationnels), mem_spanningTrees_iff_reaches_card, cycleSpace_eq_bot_of_reaches_card, cycle_eq_zero_of_spanningTree_support (sur tout corps), IsIncidenceDual.compl_mem_spanningTrees, mem_spanningTrees_iff_compl, card_spanningTrees_eq, reducedLaplacian_singleton_det_eq. Preuve par rang-noyau et potentiel indicateur de composante, complémentation des arêtes et critère de forêt de I ; réutilisation de Kirchhoff pour les cofacteurs. Candidat isolé compilé et audité ; audit global 096c à confirmer. Aucune dualité géométrique revendiquée.

### Extrait L1124–1126

#### 099b — V.1b–c
099 : échec sur deux transports dépendants ; 099b : congrArg et Eq.mp/Eq.mpr, sans changement des énoncés. Sept déclarations : mem_twoRootForests_iff_reaches_card, map_some_mem_polarTrees_iff, insertNone_mem_polarTrees_iff, card_polarTrees_eq_add, polarTree_iff_compl_twoRootForest, card_polarTree_eq_dual_twoRootForest, polarDual_reducedLaplacian_cross_eq. Critère deux racines par RootedForests, accès et cardinal |V|−2 ; deux bijections par map some/eraseNone et insertNone/eraseNone ; partition du Finset des arbres selon none ; (map some S)ᶜ = insertNone Sᶜ ; IV.3 puis matrice-arbre donnent tau(G)=F(D), et symétriquement F(G)=tau(D), avec pôles distincts côté forêt. Aucun besoin de connexité initiale pour la partition ; dualité des complétions hypothétique pour les égalités croisées. Candidat isolé conforme ; audit global à confirmer.

### Extrait L1187–1189

#### 101 — V.2a, premier bloc
Quatorze déclarations : axisGerm, axisProbe, exists_finite_coordinate_gap, nearby_coordinate_order, axisGerm_probe_iff, Quadrant, quadrantProbe, Square.OccupiesQuadrant, quadrantInside, Tiling.criticalX, Tiling.criticalY, Tiling.exists_quadrant_probe, Tiling.occupied_quadrant_inside, Tiling.existsUnique_quadrant_tile. Induction sur ensemble fini pour borne strictement positive ; trichotomie pour stabilité des comparaisons ; rayon commun par minimum ; couverture au point déplacé et disjonction des intérieurs. Les germes sont indépendants du choix du rayon. Le théorème du rayon est pour un déplacement diagonal commun, pas encore pour un voisinage ouvert arbitraire. Aucune perfection requise. Classification, coins et dénombrement non établis. Candidat isolé conforme ; audit global à confirmer.

### Extrait L1245–1247

#### 102c — V.2a.2
102 : trois erreurs de réécriture ; 102b : conversion product_eq_sprod et application directe de l’égalité des signes ; 25 déclarations aux axiomes conformes, mais installation bloquée par un avertissement unnecessarySeqFocus. 102c : remplacement local de <;> par ; conformément au diagnostic Lean ; énoncés inchangés. 25 déclarations : axisCorner axisGerm_corner_iff axisGerm_closed axisGerm_of_strict axisGerm_eq_corner_or_strict axisDirections mem_axisDirections axisDirections_card Square.localCorner Square.occupies_localCorner_iff Square.occupies_mem_carrier Square.quadrantFiber Square.mem_quadrantFiber Square.quadrantFiber_eq_product Square.quadrantFiber_card Square.quadrantFiber_eq_singleton_iff CornerIndex card_cornerIndex Tiling.cornerPoint Tiling.cornerPoint_mem_rectangle Tiling.cornerPoints Tiling.cornerFiber Tiling.mem_cornerFiber_iff Tiling.cornerFiber_sign_injective Tiling.cornerFiber_card_le_four. Germes aux bornes et à l’intérieur ; fibre produit, cardinal 1/2/4 sur le carrier ; singleton caractérise le coin indexé. Cardinal 4n des indices ; coins dans le rectangle ; injectivité des signes dans chaque fibre de coins par unicité de la pièce occupant un quadrant ; au plus quatre occurrences par point. Aucun classement exhaustif des jonctions ni comptage des extrémités établi. Candidat isolé conforme ; audit global à confirmer.

### Extrait L1304–1306

#### 103 — V.2b.1
14 déclarations : admissibleQuadrants mem_admissibleQuadrants admissibleQuadrants_card Square.quadrantFiber_card_cases Tiling.quadrantFibers_disjoint Tiling.biUnion_quadrantFibers Tiling.sum_quadrantFiber_card Tiling.localTilesOfSize Tiling.card_cornerFiber_eq_card_localTilesOfSize_one Tiling.local_quadrant_count Tiling.mem_cornerPoints_iff_pos Tiling.cornerPoints_mem_rectangle Tiling.mem_cornerPoints_of_admissible_card_one Tiling.junction_counts. Les fibres sont disjointes et couvrent les quadrants admissibles (card_biUnion). Cardinal des fibres 0/1/2/4 ; bijection des coins et des pièces singleton par projection. Identité locale q=m1+2m2+4m4 ; q=1/2/4 selon la position dans le rectangle. Si un coin existe, seuls les quadruplets (q,m1,m2,m4)=(1,1,0,0),(2,2,0,0),(4,2,1,0),(4,4,0,0) sont possibles. Tout point de q=1 est un coin. La classification est numérique ; géométrie des demi-côtés, extrémités et comptages globaux restent ouverts. Candidat isolé conforme ; audit global à confirmer.

### Extrait L1364–1366

#### 104b — V.2b.2 (premier bloc)
104 : erreur de découpage des cas dans endpoint_iff_one_ray ; 104b : introduction et élimination explicites des disjonctions, sans modifier l’énoncé. 8 déclarations dans HorizontalSides : RayPresent, rayPresent_iff_occupies, rayPresent_iff_distinct_tiles, rayPresent_of_boundary_quadrant, rayPresent_iff_support_germ, axisGerm_both_iff, rayPresent_iff_germ_at_support, endpoint_iff_one_ray. RayPresent équivaut à l’occupation d’un des quadrants adjacents par une pièce qui n’occupe pas l’autre. Si les deux quadrants sont occupés, équivalence avec distinction des pièces ; si un seul est admissible et occupé, rayon présent. Équivalence avec les germes d’un support fermé : inclusion des côtés dans les supports dans un sens, rayon choisi par écart aux coordonnées critiques dans l’autre. Disjonction des supports pour identifier la composante. Sur un support non dégénéré, extrémité iff exactement un rayon horizontal. La transposition, la classification géométrique complète et les comptages restent à faire. Candidat isolé conforme ; audit global à confirmer.

### Extrait L1482–1484

#### 105b — V.2b.3
105 : deux erreurs de précédence de la négation booléenne ; 105b : parenthésage explicite, énoncés inchangés. 17 déclarations : Square.occupiesQuadrant_transpose_iff Tiling.VerticalRayPresent Tiling.horizontalRay_iff_not_other Tiling.verticalRay_iff_not_other Tiling.horizontalRay_admissible Tiling.verticalRay_admissible Tiling.mem_cornerFiber_iff_rays Tiling.horizontalRaySigns Tiling.verticalRaySigns Tiling.mem_horizontalRaySigns Tiling.mem_verticalRaySigns Tiling.card_cornerFiber_eq_ray_product card_signs_eq_one_iff Tiling.horizontal_one_ray_mem_cornerPoints Tiling.mem_cornerPoints_transpose_iff Tiling.vertical_one_ray_mem_cornerPoints Tiling.junction_ray_counts. La bijection des coins avec les paires de rayons utilise l’admissibilité séparée des deux signes, l’unicité de l’occupant du quadrant, puis le critère de non-prolongement dans les deux directions. Un unique rayon force un coin de pièce, par un côté témoin et axisGerm_eq_corner_or_strict. Classification par le produit des nombres de signes, chacun ≤2. Le cardinal des extrémités indexées et les doubles comptages restent à formaliser. Candidat isolé conforme ; audit global à confirmer.

### Extrait L1602–1604

#### 107 — V.2c.2
13 déclarations : rectangleCorner rectangleCorner_injective rectangleCorner_admissible_card exists_rectangleCorner_of_admissible_card_one Tiling.junctionPointsOfMultiplicity Tiling.card_junctionPointsOfMultiplicity_one Tiling.biUnion_cornerFibers Tiling.sum_cornerFiber_card sum_indicator_eq_mul_card_filter Tiling.corner_count Tiling.junction_endpoint_weight Tiling.endpoint_count Tiling.component_count_add_crossings. Par bijection des coins extérieurs, partition des coins indexés et somme des indicatrices des extrémités : 4N=4+2t+4c, 2(h0+v0)=8+t, donc h0+v0+c=N+3. Sans perfection ni plongement. Candidat isolé conforme ; audit global à confirmer.

### Extrait L1778–1783

#### 110b — V.3b–d, lot groupé
110 : quatre erreurs d’élaboration et cinq avertissements ; 110b : arguments explicites et let locaux ; énoncés inchangés.
SplitComponents (32) : HorizontalSides.splitStarts HorizontalSides.splitStops HorizontalSides.splitStarts_bounds HorizontalSides.splitStops_bounds HorizontalSides.SplitComponent HorizontalSides.firstSplit HorizontalSides.splitComponent_ext HorizontalSides.nextStops HorizontalSides.nextStops_nonempty HorizontalSides.splitRight HorizontalSides.splitRight_spec HorizontalSides.splitRight_le HorizontalSides.split_no_start_between HorizontalSides.splitSupport HorizontalSides.splitSupport_subset HorizontalSides.split_original_support_mem_rectangle HorizontalSides.split_at_unique HorizontalSides.exists_split_at HorizontalSides.side_segment_bounds HorizontalSides.existsUnique_split_side HorizontalSides.splitSide HorizontalSides.splitSide_spec HorizontalSides.sideSet_subset_splitSupport HorizontalSides.splitSide_eq_of_interior HorizontalSides.splitSupport_eq_union_sides HorizontalSides.card_splitStarts HorizontalSides.sum_crossingAbscissae_card HorizontalSides.finite_splitComponents HorizontalSides.card_splitComponents HorizontalSides.split_component_count HorizontalSides.eq_firstSplit_of_no_crossings HorizontalSides.segmentData_height.
SplitNetwork (17) : HorizontalSides.splitNetwork HorizontalSides.splitPotential HorizontalSides.splitBottom HorizontalSides.splitTop HorizontalSides.split_projection_surjective HorizontalSides.split_projection_edges HorizontalSides.split_current HorizontalSides.split_current_pos HorizontalSides.splitPotential_bottom HorizontalSides.splitPotential_top HorizontalSides.split_no_loop HorizontalSides.splitTop_ne_splitBottom HorizontalSides.split_eq_bottom_of_height HorizontalSides.split_eq_top_of_height HorizontalSides.split_exists_tail HorizontalSides.split_directed_to_bottom HorizontalSides.split_connected.
Coupures non dégénérées, intérieurs disjoints dans une composante, existence/ unicité de l’affectation des côtés et support égal à leur union ; h=h0+c, h+v0=n+3. Connexité par existence d’une pièce descendante hors du pôle inférieur ; projection surjective vers HComponent, courants égaux aux côtés, pôles uniques. Candidat groupé conforme ; compilation modulaire et audit global à confirmer. Pas de preuve de dualité ni de reconstruction à ce stade.

### Extrait L1842–1847

#### 111c — V.4 groupée
111 : six zones d’erreurs d’élaboration ; 111b : arguments, réécriture, dépliage des incidences et connexité explicités, 111c : suppression du change inutile, conservation des prédicats de germes dans les indicatrices et séparation exhaustive des quatre incidences ; énoncés inchangés.
SplitIncidence (25) : HorizontalSides.inwardSide HorizontalSides.corner_mem_inwardSide HorizontalSides.corner_inward_germ HorizontalSides.axisGerm_mono HorizontalSides.split_eq_of_same_germ HorizontalSides.splitSide_eq_iff_corner_germ HorizontalSides.sideComponent_eq_iff_corner_germ HorizontalSides.split_germ_ray HorizontalSides.closed_germ_ray HorizontalSides.cutIntersection HorizontalSides.corner_pair_iff HorizontalSides.existsUnique_corner_pair HorizontalSides.corner_pair_sum HorizontalSides.germWeight HorizontalSides.germWeight_eq HorizontalSides.split_incidence_product HorizontalSides.split_endpoint_old_or_crossing HorizontalSides.component_eq_pole_of_height HorizontalSides.closed_endpoint_ray_card HorizontalSides.split_endpoint_pair_polar HorizontalSides.segmentData_full_bounds HorizontalSides.splitPole_bounds HorizontalSides.poleWeight HorizontalSides.endpoint_of_germWeight_ne_zero HorizontalSides.split_incidence_boundary.
SplitDuality (6) : HorizontalSides.completedSplitNetwork HorizontalSides.completedVerticalNetwork HorizontalSides.completed_incidence_orthogonal HorizontalSides.completion_connected HorizontalSides.completed_geometric_duality HorizontalSides.split_dual_determinants.
Par quadrant, une unique pièce contribue si les deux germes sont présents ; le produit matriciel factorise en deux poids d’intervalles ; deux poids non nuls impliquent un coin extérieur (un croisement est intérieur à la verticale non scindée). Produit ABᵀ = uvᵀ, colonnes extérieures u et −v ; connexité et h+v=n+3 impliquent IsIncidenceDual ; application à polarDual_reducedLaplacian_cross_eq. Candidat groupé conforme ; compilation modulaire et audit global à confirmer. Pas de preuve de plongement planaire ni reconstruction, ni égalité des conductances scindées à ce stade.

### Extrait L1906–1912

#### 112b — V.5, candidat conforme
HorizontalSides.completedVertical_current_some HorizontalSides.completedVertical_current_none HorizontalSides.completed_vertical_current_circulation HorizontalSides.split_divergence HorizontalSides.split_kirchhoff HorizontalSides.split_top_flux HorizontalSides.split_bottom_flux HorizontalSides.split_energy_eq_closed HorizontalSides.split_unitPotential HorizontalSides.split_reaches_poles HorizontalSides.split_conductance_eq HorizontalSides.split_resistance_eq HorizontalSides.split_dual_tree_counts HorizontalSides.split_eq_of_same_endpoints HorizontalSides.split_projection_injective_of_no_crossings. La circulation horizontale est obtenue par orthogonalité et gradient vertical complété ; le courant extérieur opposé −W est soustrait pour obtenir la divergence. Potentiel normalisé par H, conductance W/H, résistance H/W ; aucune modification des anciennes définitions. Audit global à confirmer.


#### 113 — Confirmation 112b et clôture de V
112b validé : 15 déclarations, 114 modules, 936 déclarations auditées. Voir BILAN-113.md pour le bilan, les limites et la proposition VI non implantée.

## Accès aux détails historiques
Les énoncés détaillés, hypothèses, noms de lemmes, tentatives et correctifs sont conservés sans perte dans le registre original (archive locale : `Archives/Avant-transition-01/THEOREMES.md`). Les numéros de ligne suivants désignent ce fichier figé. Les intitulés « candidat » ou « à confirmer » sont des états passés, non l’état 119e.

- L811 : 093 — Reprise critique, étude seule
- L860 : 094c — IV.1a–b, compilation isolée réussie, audit global à confirmer
- L903 : 093b — IV.1–IV.3 approuvées
- L908 : 094c — IV.1a–b, rang et espaces
- L913 : 095b — IV.1b–IV.2, candidat isolé conforme
- L918 : 096a — Confirmation 095b et préparation IV.3
- L963 : 094c — IV.1a–b validées
- L968 : 095b — IV.1b et IV.2
- L973 : 096c — IV.3a–b, candidat isolé conforme
- L977 : 097 — Confirmation 096c et clôture de IV.1–IV.3
- L1023 : 096c — IV.3a–b
- L1071 : 098b — V.1a
- L1124 : 099b — V.1b–c
- L1128 : 100 — Confirmation 099b et préparation V.2
- L1187 : 101 — V.2a, premier bloc
- L1191 : 102 — Confirmation 101
- L1240 : 101 — V.2a (premier bloc)
- L1245 : 102c — V.2a.2
- L1249 : 103 — Confirmation 102c
- L1304 : 103 — V.2b.1
- L1308 : 104 — Confirmation 103
- L1364 : 104b — V.2b.2 (premier bloc)
- L1368 : 104c — Confirmation globale
- L1424 : 105 — Préparation géométrique
- L1482 : 105b — V.2b.3
- L1486 : 106 — Confirmation 105b et préparation de V.2c.1
- L1542 : 106 — V.2c.1
- L1546 : 107 — Confirmation 106 et préparation de V.2c.2
- L1602 : 107 — V.2c.2
- L1606 : 108 — Confirmation 107 et préparation de V.3
- L1662 : 109 — Approbation de V.3 et préparation de V.3a
- L1715 : 109 — V.3a
- L1719 : 110 — Confirmation 109 et regroupement V.3b–d
- L1778 : 110b — V.3b–d, lot groupé
- L1785 : 111 — Confirmation 110b et V.4
- L1836 : 110b — Lot V.3b–d
- L1842 : 111c — V.4 groupée
- L1849 : 112 — Confirmation 111c
- L1900 : 111c — Lot V.4
- L1906 : 112b — V.5, candidat conforme
- L1910 : 113 — Confirmation 112b et clôture de V
- L1962 : 112b — Applications V.5

## 124 — VI, validé en 124a
Voir [ETUDE-124](../ETUDES/ETUDE-124.md) : principe du maximum et rationalité des potentiels polaires, récupération indexée de chaque carré de T via les réseaux de V, caractérisation existentielle exacte à dimensions et ordre fixés par des réseaux connexes à n arêtes actives et modules injectifs. Énoncés compilés et inclus dans l’audit 124a ; l’équivalence principale suppose H>0 et admet n=1. Les témoins utilisent des types de sommets `Type` munis de Fintype, des réseaux connexes avant complétion et exactement n arêtes actives. Pas de bijection de réseaux ni de normalisation générale.

## 126 — VI, validé en 126a
Voir [ETUDE-126](../ETUDES/ETUDE-126.md) : invariances sous masque, connexité après retrait polaire, reconstruction de cartes marquées. Compilation et audit réussis en 126a ; relecture de clôture dans BILAN-127. Nettoyage candidat 127, sans élargissement du périmètre.

## Clôture VI (127b)
Les énoncés validés en 122b, 124a et 126a sont conservés ; après nettoyage groupé, 156 modules et 1545 noms audités, zéro avertissement projet, axiomes usuels. Généralisations locales de paramètres de finitude superflus. Voir BILAN-127 ; pas de bijection ni normalisation générale.

## VIII.2 (141d validé)
Dualité d'incidence des complétions polaires explicites du 32×33 et reconstruction pièce par pièce par le théorème général ; aucune identification générale avec les composantes fermées ou cartes, voir [ETUDE-141](../ETUDES/ETUDE-141.md).

## 142 — validé en 142b
Réseaux de niveaux du 112×112 à 11 et 13 sommets, arêtes Fin 21, complétions à 22 arêtes, orthogonalité et relation 11+13=22+2. Reconstruction indexée et simplicité validée. Pas d’identification automatique des composantes ni de normalisation.

Validation globale 142b confirmée.

## VIII.5 — validé en 144a
Réseaux de niveaux paramétrés horizontaux de la famille large n≥2 ; paire explicite du 130×79, complétion duale et reconstruction indexée. Voir ETUDE-144.

## IX.E.7 — validé en 152d
Échange des réseaux entiers cycles/coupures sous dualité d’incidence ; isomorphisme des groupes critiques des réseaux duaux connexes, indépendance du sol et trois applications aux complétions. Voir ETUDE-152 et BILAN-153. Pas de correspondance des classes polaires affirmée.

## IX.G.3–4 — validé en 155b
Dualité polaire des réseaux à mêmes indices d'arêtes, sens indépendant des deux arêtes polaires. Pour les complétions orientées en sens opposés, la classe polaire complétée est envoyée sur l'opposée, d'où l'équivalence des quotients originaux. Voir ETUDE-155 ; extension aux identifications signées non encore fournie.

## IX.G.6 — validé en 157
Invariance du quotient polaire sous réindexation signée des arêtes des complétions, arête polaire conservée. Échange des pôles par changement de sol, classe opposée. Voir ETUDE-157.

## IX.G.7 — validé en 158a
Invariance polaire sous bijection des sommets transportant les deux pôles, indépendante de la réorientation des arêtes. Voir ETUDE-158.
