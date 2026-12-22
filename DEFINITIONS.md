# Définitions — registre conceptuel actuel

État courant : IX.K.2 intégrée et certifiée au lot 192 ; 414 modules, 4038 déclarations de la sélection historique auditées, 6938 constantes distinctes inspectées. P3 acquise le 22 décembre 2026. Voir [bilan 192](Documentation/BILANS/BILAN-192.md). Lot 191 : référence publiée.

État historique 158a ; IX.E et IX.G validées, voir bilans 153 et 159 ; choix de VII approuvés, implantation validée. VIII approuvée à la reprise 139 ; aucune modification des conventions fondamentales. Synthèse documentaire des choix existants, pas de nouvelle validation conceptuelle. Les formulations Lean font foi pour les représentations ; les publications font foi pour les notions publiées. Les notices anciennes et leurs variantes sont conservées intégralement dans le registre original (archive locale : `Archives/Avant-transition-01/DEFINITIONS.md`). D01–D06 demeurent des identifiants historiques.

## Pavages et fondations
Tiling W H n, Square : famille indexée de carrés fermés axiaux positifs, intérieurs disjoints et union exacte. IsPerfect = injectivité des côtés (n=1 autorisé, contrairement à B02). IsComposite = sous-famille propre ≥2 pièces de réunion rectangulaire ; IsSimple = non-composé. IsIntegral iff côtés entiers ; IsPrimitive = PGCD des côtés 1, non celui des dimensions. PackedTiling.Equivalent : homothétie positive, réindexation, réflexion, transposition ; non équivalence historique B02 §7.1. Certificats naturels : constructions auxiliaires, non définitions. HComponent : composantes des côtés fermés, contacts ponctuels inclus, segments ; LevelNetwork agrège par hauteur, projection non nécessairement injective. IntersectionGraph auxiliaire simple, distinct du réseau électrique.

**Notices historiques à consulter** (lignes du registre original, parfois propositions remplacées) :
- L21–27 : Questions de revue prioritaires
- L28–40 : Revue scientifique 01 — choix à discuter (027)
- L41–49 : Revue scientifique 02 — représentations proposées (028)
- L50–53 : Formalisation 029 — représentation du graphe d'intersection
- L54–58 : 031 — Contrôle des sources et notion à étudier
- L59–65 : 032 — Portée des représentations relues
- L66–71 : 033 — Points de vigilance
- L72–75 : 037b — Composantes des côtés horizontaux (T03)
- L76–79 : 038 — Réseau abstrait par composantes
- L80–83 : 043b — Projection des composantes sur les niveaux
- L148–151 : 071b · II.2b
- L152–155 : 072b · Automorphismes
- L164–167 : 075b · Sommets intérieurs incidents
- L172–175 : 084b · Portée des théorèmes d’ordre
- L204–207 : 093b — Choix abstraits approuvés, géométrie différée
- L208–211 : 094c — IV.1, espaces d’incidence
- L212–215 : 095b — IV.1b–IV.2
- L216–219 : 096c — IV.3
- L236–239 : 102c — Coins et fibres
- L244–247 : 104b — Demi-côtés horizontaux
- L248–251 : 105b — Rayons verticaux et signes
- L272–275 : 110b — Coupures scindées
- L276–279 : 111c — Incidences géométriques

## Réseaux et algèbre

**Synthèse transversale E7 :** les conventions historiques unitaires ci-dessous sont complétées par les définitions pondérées et les transferts de IX.J.1, les sommes et polynômes de IX.J.2, puis les forêts doublement enracinées et les mineurs quelconques de IX.J.3. Voir les sections correspondantes en fin de registre et les [relations scientifiques](Documentation/Theoremes/Algebre-Arithmetique.md). Les constructions totalisées restent distinctes de leurs interprétations sous hypothèses.

Network V E : tail/head, identités d’arêtes, boucles et parallèles, conductances unitaires. Incidence A : + au tail, − au head ; courant Aᵀp, divergence Ai, L=AAᵀ. Dirichlet frontière quelconque ; distinguer courant de potentiel et flot arbitraire. Grandeurs effectives sous conditions de pôles distincts et reliés. Restriction par sous-type d’arêtes, ne pas fusionner les parallèles. Forêts couvrantes enracinées : une racine par composante ; cofacteurs principaux, cas limites dans notices 057–061b3.

**Notices historiques à consulter** (lignes du registre original, parfois propositions remplacées) :
- L84–87 : 049 — Choix variationnels proposés (non implantés)
- L88–91 : 050 — Accord sur les choix de 049
- L92–95 : 051 — Grandeurs effectives (choix 049 approuvés en 050)
- L96–99 : 055 — Unimodularité totale et incidence
- L100–103 : 057 — Propositions conceptuelles I.6 (à approuver)
- L104–131 : Approbation des choix de 057
- L132–135 : Types finis à ordre fixé (065)

## Ordres et séparations
Support simple : adjacence sans boucles, distinct du réseau indexé ; séparation d’arêtes = partition indexée avec ≥2 arêtes par partie et frontière commune ≤2 sommets. IsVertexConnected G 3 impose >3 sommets et connexité après suppression de moins de 3 sommets. Complétion de support simple par insertion vs arête indexée Option E. Résolution partielle R⊆crossingPoints : scissions paramétrées, supports adjacents peuvent se toucher. Pas de nouvelle définition de simplicité.

**Notices historiques à consulter** (lignes du registre original, parfois propositions remplacées) :
- L136–139 : 068 · Distinctions à conserver
- L140–143 : 069 · Coupure d’arêtes
- L144–147 : 070 · Support simple
- L156–159 : 073 · Pôle de degré un
- L160–163 : 074 · Domaine de la minimisation
- L168–171 : 076 · Jumeaux
- L176–179 : 085 — Étude, aucun nouveau choix
- L180–183 : 086 — Propositions non implantées
- L184–187 : 087 — III.1a, représentations retenues
- L188–191 : 088 — III.1b
- L192–195 : 089 — III.2 et III.3a
- L196–199 : 090 — III.3b–III.4
- L200–203 : 091 — Complétion polaire abstraite
- L280–283 : 115 — Séparations et scission partielle (choix approuvés)
- L284–287 : 116 — Compléments aux scissions et séparations
- L288–291 : 117 — Auxiliaires de la réciproque

## Dualité
cycleSpace=ker A, cutSpace=im Aᵀ ; IncidenceOrthogonal=ABᵀ=0 sur ℤ. IsIncidenceDual ajoute connexité non vide et |V|+|U|=|E|+2 ; extension aux boucles de Biggs, pas de plongement implicite. addPolarEdge : Option E, none ajoutée, some e conservée ; distinguer de support simple. HComponent fermé conservé ; coupure scindée indexée par (composante, abscisse gauche), scission de croisements, pas de tous contacts ponctuels.

**Notices historiques à consulter** (lignes du registre original, parfois propositions remplacées) :
- L220–223 : 097 — Bilan conceptuel IV
- L224–227 : 098 — Accord V et choix V.1a
- L228–231 : 100 — Étude conceptuelle V.2
- L232–235 : 101 — Germes de quadrants
- L240–243 : 103 — Classification locale
- L252–255 : 106 — Extrémités
- L256–259 : 107 — Classes de jonctions
- L260–263 : 108 — Choix conceptuel proposé pour V.3
- L264–267 : 109 — Approbation
- L268–271 : 109 — Croisements

## Dessins et cartes
PlaneDrawing : arcs continus simples indexés sans boucle ; auxiliaires HeightDrawing, TrackLayout, Warp, HorizontalContraction. Dart E=E×Bool ; renversement α, rotation σ, facePerm=σ∘α ; Classes quotient SameCycle, Labels surjectifs à fibres exactes, RotationMap.Realizes. Cartes avec boucles/parallèles, caractéristique d’Euler entière. Pas de correspondance automatique entre dessin, carte et dualité d’incidence ; pas de quotient topologique ni classification de surfaces.

**Notices historiques à consulter** (lignes du registre original, parfois propositions remplacées) :
- L292–296 : 118 — Plongements (la notice candidate 119 à la fin du fichier est à lire avec la confirmation 119e)

## Revue restante
Les équivalences avec les notions publiées doivent être justifiées au cas par cas. La normalité de B02, la correspondance dessin-carte et la récupération des réseaux initiaux restent à distinguer de la reconstruction acquise. Ancienne proposition 025 : historique (décision 026), pas de chantier actif. Les questions de la table initiale (lignes 1–27) sont historiques ; lire avec les notices ultérieures et [THEOREMES.md](THEOREMES.md).

## VI — choix de reconstruction (122b validé)
Orientation approuvée après 121 ; aucun changement de `Network`, `Square`, `Tiling`. Complétion de G orientée haut→bas, de D gauche→droite ; les arêtes originales partagent les mêmes indices et les mêmes courants signés. Carré semi-ouvert auxiliaire : côtés gauche/inférieur inclus, droit/supérieur exclus ; le pavage final utilise les carrés fermés. Une arête active est un indice de courant non nul ; côté = module, coordonnées inférieures = minima des potentiels. Pas d’identification automatique entre sommets initiaux et composantes du pavage. Voir [étude 122](Documentation/ETUDES/ETUDE-122.md) ; validation formelle confirmée en 122b.

## VII — choix auxiliaires (129c validé)
`RectangleCell` : rectangle axial positif translaté ; `RectanglePartition` : famille indexée de cellules fermées à intérieurs disjoints, recouvrement exact ; ce certificat ne remplace pas Tiling. Assemblage par indices Sigma, ordre somme, substitution par translation et homothétie. `NontrivialPerfectTiling` retient IsPerfect et 1<n. `PerfectAvoidance` quantifie sur tout Finset de tailles interdites, équivalent à l’existence d’une suite disjointe. `widePair j`=(φ_{j+1},φ_j), décalage d’indice explicite. Voir ETUDE-128-T14 et ETUDE-129.

## VII — certificat 130a validé
`cornerStep a x` est l’indicatrice de a≤x ; `cornerBox` est un produit de deux différences d’indicatrices. `RectanglePartition.ofCornerCount` utilise une égalité de comptage semi-ouvert pour obtenir la partition fermée. `WidePiece j` = Fin j × Fin 3 ⊕ Fin 4 ; `wideTiling j` a 3j+4 pièces et est parfait pour j≥2. `RotorStencil` indexe les 15 carrés puis les six rectangles ; ses dimensions et sa partition sont validées. Aucun changement de Square ou Tiling.

## VII — rotor 131b validé
`RotorCellIndex` = Fin 15 ⊕ Fin 6, `rotorLocalOrder N` vaut 1 ou N ; `rotorModelSide` conserve les côtés du motif et les côtés des copies homothétiques du pavage auxiliaire. `rotorFixedPolynomial` et `rotorDenPolynomial` représentent les tailles fixes et le côté extérieur avant normalisation. Aucune modification des types fondamentaux.

## VIII — certificats 142b validés
`Square.fitsBox`, `Square.apartBox` : containment et séparation axiale d’un carré par rapport à un rectangle fermé/ouvert. `CornerSimplicityTest` : pour chaque couple de coins dont les deux pièces sont contenues et pour lequel chaque pièce est contenue ou séparée, toutes les pièces ou seulement la première sont contenues. `NatCornerSimplicityTest` transporte le test aux données naturelles ; sa relation à IsSimple requiert un Tiling représentant ces données. Aucune modification des définitions fondamentales.

## VIII.4 — validé en 143a
`PermutationOrbits.forward` itère une permutation ; représentants et distances certifient exactement ses fibres. `RotationMap.pairedOrigin` associe à une demi-arête le couple de ses deux origines dans les réseaux étiquetés. `primalLabel`, `dualLabel` sont les équivalences des quotients canoniques avec les labels, arêtes inchangées. Aucun changement de RotationMap, Network ou Tiling.

## VIII.5 — validé en 144a
`WideHVertex n` = Fin 3 ⊕ Fin (n+1), étiquettes des niveaux horizontaux, pas des composantes. `wideHNetwork` conserve les indices de pièces du pavage large original. Les deux exemples naturels sont liés à la famille par une réindexation. Aucun changement de définition fondamentale.

## IX.E.1 — validé en 147b
Network.treeForestFactor : PGCD des deux comptages. Tiling.levelElectricalMultiplier : quotient de la valeur absolue du mineur à deux pôles par la hauteur naturelle fournie, interprété comme m seulement pour la vraie hauteur primitive.

## IX.E.2 — validé en 147b
ClearsDenominators : multiplicateur naturel effaçant tous les dénominateurs. Network.IsUnitCurrentPotential : potentiel nul au sol, flux unitaire à la source, harmonicité ailleurs. groundedSource : vecteur source indicateur sur les sommets hors sol.

## IX.E.3 — validé en 148b
IntegerMatrixCokernel A : quotient du module des vecteurs entiers par l'image linéaire de A. Network.CriticalGroup b : ce quotient pour le laplacien entier réduit au sommet b ; défini aussi sans connexité, finitude sous connexité à b. polarClass a b : classe du vecteur source hors sol. polarIndex a b : index du sous-groupe additif engendré par cette classe ; interpretation comme cardinal du quotient en cas fini.

## IX.E.4 — validé en 149
Aucune nouvelle définition ; génération polaire : le sous-groupe AddSubgroup.zmultiples de la classe polaire est égal au sous-groupe maximal.

## IX.E.5 — validé en 150a
IntegerSmithCertificate A d : matrices gauche/droite et inverses entiers bilatéraux, égalité L A R = diag(d) ; PositiveSmithFactors : positivité et divisibilité croissante sur Fin. La définition générale du certificat accepte aussi d=0 (ZMod 0 = Z), la condition positive séparée est vérifiée dans les exemples connexes.

## IX.E.6 — validé en 151a
IntegerPolarQuotient A s : conoyau entier modulo le sous-module engendré par la classe de s ; Network.PolarQuotient a b : s est la source polaire ancrée. Transport ofEq d'un certificat sur une matrice égale : champs numériques conservés définitionnellement.

## IX.E.7 — validé en 152d
Network.intCycleLattice = noyau de l'incidence entière ; Network.intCutLattice = image de l'incidence entière transposée ; Network.EdgeCriticalQuotient = quotient du module entier des arêtes par leur somme.

## IX.G.2 — validé en 155b
PreservesMarkedClass : f(p)=q ; PreservesMarkedClassUpToSign : f(p)=±q ; PreservesMarkedSpan : f(Zp)=Zq. Le troisième conserve le sous-module sans imposer un générateur précis. Implémentation de ces notions comme propriétés d'une équivalence linéaire entre modules sur Z ; les groupes critiques marqués sont les couples (K,p) ou (K,Zp).

## IX.G.7 — validé en 158a
deleteCoordinate a : projection linéaire entière supprimant la coordonnée a de la cible. IntegerDeletedRowCokernel A a : conoyau rectangulaire de A privé seulement de la ligne a. Network.reindexVertices et groundedVertexEquiv : bijection des étiquettes de sommets, arêtes inchangées, restriction de la bijection aux compléments des sols transportés.

## Repère architectural 161
Les espaces de noms et définitions scientifiques restent inchangés ; voir [architecture](Documentation/ARCHITECTURE-161.md).

161 validée ; aucun changement des définitions ou espaces de noms scientifiques. Voir [bilan architectural 162](Documentation/BILANS/BILAN-162.md).

## IX.H.1 — validé en 164a (163)
Network.edgeRank S : rang de l'incidence rationnelle du réseau restreint à S, tous les sommets conservés. edgeColumnSpan K S : sous-module engendré par les colonnes d'incidence indexées par S. edgeNullity S : |S|−edgeRank S. IsEdgeIndependent S : edgeRank S=|S|. Ces définitions distinguent les indices parallèles et admettent les boucles et le réseau vide.

## IX.H.1 — validé en 164a (164)
Network.IsEdgeBasis B S : B⊆S, indépendance de B et égalité de rang avec S. Network.IsEdgeForest S : pour chaque e∈S, ses extrémités ne sont pas reliées par S privé de e. Cette caractérisation compte chaque indice d’arête, conserve tous les sommets et exclut boucles et paires parallèles.

## IX.H.2 — validé en 165d
Network.ContractVertex e : représentants v tels que v≠head e ou v=tail e. contractVertex identifie head à tail ; contractNetwork conserve les labels des arêtes à titre intermédiaire ; contractEdge et deleteEdge utilisent univ.erase e. Network.edgeBases S : famille des bases de S, définie par filtrage des parties de S. La contraction d’une boucle ne supprime aucun sommet et retire l’indice contracté.

## IX.H.3–4 — validé en 166a
Network.rankGenerating S x y : somme sur A⊆S de x^(r(S)−r(A)) y^(|A|−r(A)), à valeurs dans un semi-anneau commutatif. Network.tutteValue S x y : substitution x−1,y−1 dans un anneau commutatif. Network.tuttePolynomial S : même formule dans MvPolynomial (Fin 2) ℤ, variables X 0 et X 1. Les indices demeurent distincts en présence d’arêtes parallèles.

## IX.I.1 — validation ciblée 171a
pairSource R a b(v)=delta_a(v)-delta_b(v), groundedPairSource restriction hors du sol g.
Network.groundedTransfer K g a b c d = s_cd^T L_g^(-1) s_ab, sur un corps ; Network.groundedTranspedance g a b c d = s_cd^T adj(L_g) s_ab entier. Indépendance du sol et interprétation électrique sous connexité ; couples dégénérés autorisés. Network.groundedTransferPotential = prolongement nul de la solution réduite (réel). Inverse totalisé algébrique, pas d'interprétation de la solution si singularité. Voir étude 171, correction 171a.

## IX.I.1–2 — validation ciblée 172b
groundedTransferForm forme bilinéaire de l'inverse réduit ; groundedGeneralPotential pour sources pleines ; sourceTransfer sur couples de sources pleines, indépendant du sol si équilibrées et réseau connexe. Pas de nouvelle définition publique dans le candidat 173.

## IX.I.3 — validation ciblée 174a
Network.fullCurrent a b e := transpedance de ab observée sur l'arête orientée e, sol b ; Network.currentReduction a b := PGCD des valeurs absolues des fullCurrent sur les indices d'arêtes (positif sous connexité et pôles distincts).

## IX.I.4 — validation ciblée 179
Network.NoPolarPairCut : aucune coupure formée exactement par les deux indices distingués n'a ses deux pôles du même côté. Exclusion de l'une des causes d'imperfection triviale de B02, indépendante de l'orientation. Voir ImperfectionCutStructure et étude 179.

## IX.I — état validé
Les définitions et conventions ci-dessus sont validées globalement en 182c ; [bilan 183](Documentation/BILANS/BILAN-183.md).

## IX.J.1 — réseaux pondérés (185, validée)

Les 17 définitions suivantes complètent les définitions unitaires sans
changer Network. c est une fonction sur les indices d'arêtes, r=1/c
pour les conductances strictement positives.

- Network.weightedLaplacian et weightedReducedLaplacian (B diag(c) Bᵀ et restriction hors frontière) sur anneau commutatif.
- Network.weightedCurrent : I_c(p)=c·∇p ; Network.weightedEnergy : somme c(∇p)² ; weightedFlowEnergy : somme (1/c) f².
- Network.weightedDirichletPotential : construction totalisée par inverse réduit et extension par zéro, spécification sous c>0 et accès à la frontière.
- Network.IsWeightedUnitPotential, weightedUnitPotential : conditions et construction de Dirichlet à deux pôles distincts.
- Network.weightedEffectiveConductance : flux du potentiel unitaire, éventuellement nul pour pôles déconnectés.
- Network.weightedEffectiveResistance, weightedUnitCurrentPotential, weightedUnitFlow : résistance, potentiel et courant normalisés, sous connexité des pôles.
- Network.weightedGroundedGeneralPotential : potentiel mis à la masse par inverse ; weightedGroundedTransferForm : forme bilinéaire réduite ; weightedSourceTransfer : premier argument injecté, second mesuré (t_gᵀ L⁻¹ s_g).
- Network.weightedPotentialTransfer et weightedCurrentTransfer : transferts d'arête, courant physique égal à c_f fois le transfert de potentiel vers f.

Les définitions matricielles totalisées ne dispensent pas des hypothèses des
théorèmes d'interprétation. Voir [bilan 185](Documentation/BILANS/BILAN-185.md).

## IX.J.2 — intégration 187

Douze nouvelles définitions, sans modification des définitions historiques :

- edgeSetWeight : produit des poids sur une famille finie d’indices d’arêtes.
- edgeSetExponent : exposant caractéristique d’une famille finie, à support fini.
- retainedEdgeEmbedding : plongement canonique des indices retenus dans les indices originaux.
- Network.weightedRootedForestSum : somme des poids multiplicatifs sur les forêts enracinées historiques.
- Network.weightedSpanningTreeSum : somme des poids multiplicatifs sur les arbres couvrants historiques.
- positiveEdgeSupport : famille des indices de poids réel strictement positif.
- Network.rootedForestPolynomial : polynôme multivarié des forêts enracinées.
- Network.spanningTreePolynomial : polynôme multivarié des arbres couvrants.
- Network.basisPolynomial : polynôme multivarié des bases graphiques de la famille considérée.
- Network.allRootedForestPolynomial : polynôme conjoint des indices d’arêtes et des racines.
- Network.weightedAllRootedForestSum : somme pondérée sur les familles de forêts et leurs choix distincts de racines.
- Elementary.twoComponentNetwork : réseau fini de certification à deux composantes.

Les familles historiques et les conventions de Network sont conservées. Les poids nuls sont admis dans les résultats combinatoires appropriés, sans extension automatique de leur interprétation électrique. Voir le [registre exhaustif](Documentation/ETUDES/ETUDE-187-INTEGRATION.md). P3 approuvée.

## IX.J.3 — lot 189 certifié, P3 acquise

Les 34 nouvelles définitions suivantes appartiennent à l’espace de noms `Theorie.Reseaux` ; aucune définition historique n’est modifiée.

- `Network.IsDoubleRootedForest`.
- `Network.doubleRootedForestCoefficient`.
- `Network.doubleRootedSpanningForests`.
- `Network.forestSeparationIndicator`.
- `Network.forestSignedSeparation`.
- `Network.groundedElementaryTransfer`.
- `Network.groundedElementaryTransferNumerator`.
- `Network.groundedForestNumerator`.
- `Network.groundedInverseKernel`.
- `Network.reachedRoot`.
- `Network.rootCorrespondence`.
- `Network.rootCorrespondencePerm`.
- `Network.rootCorrespondencePermOfCard`.
- `Network.separatingTwoComponentSpanningForests`.
- `Network.signedDoubleRootedForestSum`.
- `Network.twoComponentSpanningForests`.
- `augmentedColumns`.
- `augmentedMinorExponent`.
- `chaikenCommonRootNetwork`.
- `chaikenEdgelessNetwork`.
- `chaikenK4NegativeForest`.
- `chaikenK4Network`.
- `chaikenK4PositiveForest`.
- `chaikenSingleEdgeNetwork`.
- `deletedPositionSign`.
- `finAugmentedColumns`.
- `leadingColumnIndex`.
- `orderedComplementEquiv`.
- `orderedDeletedMinor`.
- `trailingColumnIndex`.
- `trailingColumnPerm`.
- `truncateComplementEnumeration`.
- `truncateRootEnumeration`.
- `vertexUnitColumns`.

Les constructions totalisées, notamment les inverses et quotients, ne dispensent pas des hypothèses des théorèmes d’inversibilité et d’interprétation physique. Voir le [registre exhaustif 189](Documentation/ETUDES/ETUDE-189-INTEGRATION.md).

## IX.J.4 — lot 190 intégré et certifié, P3 acquise

Les 12 nouvelles définitions sont réparties entre trois espaces de noms ; aucune définition historique n’est modifiée.

Dans `Theorie` :

- `transferPrincipalMinor`.

Dans `Theorie.Reseaux` :

- `Network.potentialTransferMatrix`.
- `Network.currentTransferMatrix`.
- `transferOrientationSign`.
- `Network.symmetricTransferMatrix`.
- `Network.weightedSpanningTreeContainingSum`.
- `Network.integralTransferNumerator`.
- `Network.weightedSpanningTreeMixedSum`.

Dans `Theorie.Reseaux.Elementary` :

- `transferTriangleNetwork`.
- `transferTriangleLeft`.
- `transferTriangleRight`.
- `transferTrianglePolar`.

La matrice de transfert potentiel Z, la matrice de transfert courant Y et la matrice symétrisée P sont distinctes. La symétrisation utilise les racines carrées des conductances réelles. Les propriétés de projection, les interprétations électriques et probabilistes et les identités normalisées conservent les hypothèses exactes de leurs théorèmes. Les inverses et quotients totalisés ne constituent pas une garantie d’inversibilité ou de positivité.

Le numérateur entier utilise l’adjugée du laplacien réduit. Les familles contenant des arêtes prescrites et les familles soumises à des prescriptions mixtes sont définies indépendamment de leur interprétation probabiliste.

La restriction des familles finies réutilise directement `Finset.subtype` de Mathlib ; aucune définition redondante propre au projet n’est introduite.

Voir le [registre exhaustif 190](Documentation/ETUDES/ETUDE-190-INTEGRATION.md).

## Mission019 — intégration 191

IX.K.1 : réseaux entiers graphiques et réalisations
euclidiennes intrinsèques.

État : intégré et compilé ; certification consolidée
et P3 étaient en attente au stade préparatoire.

Les constructions introduites concernent notamment :

- les réalisations euclidiennes des réseaux entiers ;
- les réseaux de cycles et de coupures ;
- les indices d'arbres et de coarbres ;
- les bases fondamentales entières ;
- les formes bilinéaires et matrices de Gram ;
- les bases intrinsèques et covolumes géométriques ;
- les réalisations nécessaires aux certificats métriques.

Inventaire explicite : 56 définitions, 3 abréviations
et 3 instances.

Registre nominatif exhaustif :
[Étude 191](Documentation/ETUDES/ETUDE-191-INTEGRATION.md).

- `integralEmbedding` — def ; Fondations.EuclideanIntegralLattices ; P2 : A.
- `euclideanLattice` — def ; Fondations.EuclideanIntegralLattices ; P2 : A.
- `euclideanSpan` — def ; Fondations.EuclideanIntegralLattices ; P2 : A.
- `euclideanCycleLattice` — def ; Graphes.EuclideanIncidenceLattices ; P2 : A.
- `euclideanCutLattice` — def ; Graphes.EuclideanIncidenceLattices ; P2 : A.
- `euclideanCycleSpan` — def ; Graphes.EuclideanIncidenceLattices ; P2 : A.
- `euclideanCutSpan` — def ; Graphes.EuclideanIncidenceLattices ; P2 : A.
- `euclideanLatticeEquiv` — def ; Fondations.EuclideanIntegralLattices ; P2 : A.
- `euclideanLattice_discrete` — instance ; Fondations.EuclideanIntegralLattices ; P2 : A.
- `intrinsicLattice` — def ; Fondations.EuclideanIntegralLattices ; P2 : A.
- `intrinsicLattice_discrete` — instance ; Fondations.EuclideanIntegralLattices ; P2 : A.
- `intrinsicLattice_isZLattice` — instance ; Fondations.EuclideanIntegralLattices ; P2 : A.
- `intrinsicLatticeEquiv` — def ; Fondations.EuclideanIntegralLattices ; P2 : A.
- `integralIntrinsicEquiv` — def ; Fondations.EuclideanIntegralLattices ; P2 : A.
- `realEdgeCoordinates` — def ; Graphes.EuclideanIncidenceLattices ; P2 : A.
- `historicalEuclideanCycleSpace` — def ; Graphes.EuclideanIncidenceLattices ; P2 : A.
- `historicalEuclideanCutSpace` — def ; Graphes.EuclideanIncidenceLattices ; P2 : A.
- `signedEdgeEquiv` — def ; Graphes.EuclideanIncidenceLattices ; P2 : A.
- `edgeRelabelEquiv` — def ; Graphes.EuclideanIncidenceLattices ; P2 : A.
- `restrictIntegralEquiv` — def ; Graphes.EuclideanIncidenceLattices ; P2 : A.
- `reorientCycleEquiv` — def ; Graphes.EuclideanIncidenceLattices ; P2 : A.
- `reorientCutEquiv` — def ; Graphes.EuclideanIncidenceLattices ; P2 : A.
- `reindexEdgesCycleEquiv` — def ; Graphes.EuclideanIncidenceLattices ; P2 : A.
- `reindexEdgesCutEquiv` — def ; Graphes.EuclideanIncidenceLattices ; P2 : A.
- `GroundIndex` — abbrev ; Graphes.FundamentalIntegralBases ; P2 : B.
- `treeIndexEquiv` — def ; Graphes.FundamentalIntegralBases ; P2 : B.
- `treeIncidence` — def ; Graphes.FundamentalIntegralBases ; P2 : A.
- `treeIncidenceInverse` — def ; Graphes.FundamentalIntegralBases ; P2 : A.
- `CotreeIndex` — abbrev ; Graphes.FundamentalIntegralBases ; P2 : B.
- `cotreeIncidence` — def ; Graphes.FundamentalIntegralBases ; P2 : A.
- `fundamentalMatrix` — def ; Graphes.FundamentalIntegralBases ; P2 : A.
- `treeCotreeEquiv` — def ; Graphes.FundamentalIntegralBases ; P2 : B.
- `fundamentalCycleBlocks` — def ; Graphes.FundamentalIntegralBases ; P2 : D.
- `fundamentalCutBlocks` — def ; Graphes.FundamentalIntegralBases ; P2 : D.
- `fundamentalCycleVector` — def ; Graphes.FundamentalIntegralBases ; P2 : A.
- `fundamentalCutVector` — def ; Graphes.FundamentalIntegralBases ; P2 : A.
- `fundamentalCutPotential` — def ; Graphes.FundamentalIntegralBases ; P2 : D.
- `fundamentalSeparationVector` — def ; Graphes.FundamentalIntegralBases ; P2 : D.
- `cycleCoordinateMap` — def ; Graphes.FundamentalIntegralBases ; P2 : A.
- `cutCoordinateMap` — def ; Graphes.FundamentalIntegralBases ; P2 : A.
- `cycleCoordinateEquiv` — def ; Graphes.FundamentalIntegralBases ; P2 : A.
- `cutCoordinateEquiv` — def ; Graphes.FundamentalIntegralBases ; P2 : A.
- `fundamentalCycleBasis` — def ; Graphes.FundamentalIntegralBases ; P2 : A.
- `fundamentalCutBasis` — def ; Graphes.FundamentalIntegralBases ; P2 : A.
- `cotreeIndexEquiv` — def ; Graphes.FundamentalIntegralBases ; P2 : D.
- `groundIndexEquiv` — def ; Graphes.FundamentalIntegralBases ; P2 : D.
- `integralLatticeBilin` — def ; Graphes.IncidenceLatticeGram ; P2 : B.
- `integralGram` — def ; Graphes.IncidenceLatticeGram ; P2 : B.
- `intrinsicIntegralBasis` — def ; Graphes.IncidenceLatticeCovolume ; P2 : B.
- `intrinsicRealBasis` — def ; Graphes.IncidenceLatticeCovolume ; P2 : B.
- `geometricCovolume` — def ; Graphes.IncidenceLatticeCovolume ; P2 : A.
- `algebraicCovolume` — def ; Graphes.IncidenceLatticeCovolume ; P2 : A.
- `intrinsicOrthonormalBasis` — def ; Graphes.IncidenceLatticeCovolume ; P2 : B.
- `intrinsicCoordinateMatrix` — def ; Graphes.IncidenceLatticeCovolume ; P2 : D.
- `TriangleEdge` — abbrev ; Certification.IncidenceLatticeMetric ; P2 : D.
- `metricTree` — def ; Certification.IncidenceLatticeMetric ; P2 : D.
- `metricTriangle` — def ; Certification.IncidenceLatticeMetric ; P2 : D.
- `metricTriangleTree` — def ; Certification.IncidenceLatticeMetric ; P2 : D.
- `metricCycleFour` — def ; Certification.IncidenceLatticeMetric ; P2 : D.
- `metricCycleFourTree` — def ; Certification.IncidenceLatticeMetric ; P2 : D.
- `metricTriangleDual` — def ; Certification.IncidenceLatticeMetric ; P2 : D.
- `zeroIntegralBasis` — def ; Fondations.EuclideanIntegralLattices ; P2 : B.

## Approbation P3 — Mission019 — lot 191

État historique du lot 191 au 22 décembre 2026 :

IX.K.1 intégrée, certifiée et approuvée en P3.

407 modules ; 4038 déclarations de la sélection
historique auditée ; 6595 constantes distinctes
inspectées.

Mission019 : 267 déclarations intégrées,
386 constantes inspectées, aucune anomalie
ni divergence.

Lot 191 : référence scientifique approuvée.

Phase 6.1 autorisée ; publication non autorisée à la date de P3.

Cette actualisation prévaut sur les mentions
préparatoires antérieures relatives au lot 191.

## Autorisation de publication — Mission019 — lot 191

Autorisation acquise le 22 décembre 2026.

Lot 191 : référence scientifique approuvée et
autorisée à la publication sur origin/main.

Phase 6.1 approuvée ; phase 6.2 acquise ;
phase 6.3 autorisée.

À la date de cette autorisation, la publication effective restait à confirmer.
Les mentions préparatoires antérieures sont historiques.

## Publication effective — Mission019 — lot 191

Publication scientifique confirmée le 22 décembre 2026
à 01:14:41 UTC sur origin/main.

Commit scientifique officiel :
a862093be81d9f6ce37945c8e2ae92c601bada0c.

Concordance locale et distante vérifiée.
Le lot 191 devient la référence scientifique publiée.
Le lot 190 est conservé comme référence historique.

P1, P2 et P3 acquises.
21 objectifs validés, 267 déclarations intégrées,
407 modules et 6595 constantes distinctes inspectées.
Les 272 déclarations expérimentales sont préservées.

Aucune modification des sources certifiées.
À cette étape historique du lot 191, IX.K.2–IX.K.4 et IX.L restaient non engagées.

Les mentions antérieures de publication en attente
décrivent les étapes précédant le push officiel.

## Lot 192 — Conventions scientifiques de IX.K.2

- `integralSupport` : support fini entier, compatible avec Function.support.
- `quadraticNorm` : somme des carrés des coordonnées entières.
- `IsMinimumNonemptyCutCard` : minimum des cardinaux des coupures non vides.
- `IsEdgeConnectivity` : minimum sur les partitions non triviales des sommets ; existence pour deux sommets distincts, valeur zéro en cas de non-connexité, coïncidence avec le minimum précédent sous connexité.
- `HasEvenIndexedDegrees` : parité des degrés indexés, boucles comptées deux fois ; aucune affirmation de parcours eulérien global.
- `IsBipartite` : bipartition respectant toutes les arêtes indexées, équivalente à la bipartition du support simple avec absence de boucles.
- `IsOrthogonallyIndecomposable` : absence de décomposition orthogonale en deux facteurs non nuls ; distinction explicite du réseau nul.
- `HasNoCircuitSeparatingPartition` : absence de partition non triviale séparant les circuits ; cas vide explicite. Identification matroïdale générale différée à IX.L.2.

Les formulations Lean certifiées font foi. Voir le [registre 192](Documentation/ETUDES/ETUDE-192-INTEGRATION.md).
