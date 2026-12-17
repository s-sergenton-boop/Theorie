# Séparateurs et simplicité

État 119e, consolidé en transition 121. T03, T11, T13.

**Statut :** énoncés présents dans les sources, validation formelle globale 119e rapportée ; ni recompilation ni nouvelle revue conceptuelle/mathématique exhaustive. Les formulations ci-dessous sont des synthèses ; consulter les signatures exactes. Les études et décisions historiques ne valent pas validation indépendante.

## Acquis et portée
VertexSeparators/InducedComponents ; BoundaryExtrema/ComponentBounds ; VerticalSections/IncidentSections ; IncidentRegion ; IncidentComposite/PolarCompletion. Frontière ≤2 et composante intérieure connexe ⇒ région incidente rectangulaire (sans perfection ni planéité), composée si propre. Parfait simple n>1 ⇒ aucune arête polaire initiale, support complété à n+1 arêtes et 3-connexe. BILAN-092 ; réciproque corrigée en III.6.

### III.6 (114–117b)
ETUDE-114 : réciproque naïve fausse sur support simple (32×33 + carré 33) ; argument mathématique conservé, certification particulière différée. 115b–116e : séparations d’arêtes indexées (≥2 arêtes par partie, ≤2 sommets communs, Option Fin n), résolution partielle S, affectation unique, projections et équivalences extrêmes, connexité, lien séparations/3-connexité, sections des familles de pièces et extraction. 117b : RectangleBoundary/Crossings/Separations, SimplicityCriteria ; scission aux deux verticales du sous-rectangle à hauteur strictement intermédiaire. Parfait : composé ssi une résolution admet une séparation ; simple ssi toutes n’en admettent pas ; pour 1<n, simple ssi absence de carré de pleine hauteur et tous supports complétés 3-connexes. Sans croisement, résolution vide suffit. ETUDE-114/116/117, BILAN-117.

## Limites et distinctions
La réciproque naïve est fausse (ETUDE-114, argument papier, certification différée). Sous perfection et 1<n, `simple_iff_no_full_height_and_all_partial_three_connected` exige absence de pièce de côté H et 3-connexité pour tout R⊆crossingPoints ; sans croisement, résolution vide. Ne pas supprimer ces conditions.

## Correspondances Lean
`composite_iff_exists_partial_edgeSeparation`, `simple_iff_all_partial_no_edgeSeparation`, `simple_iff_no_full_height_and_all_partial_three_connected`.

Modules structurants : [Reseaux/VertexSeparators.lean](../../Reseaux/VertexSeparators.lean), [Pavages/IncidentRegion.lean](../../Pavages/IncidentRegion.lean), [Pavages/PolarCompletion.lean](../../Pavages/PolarCompletion.lean), [Reseaux/EdgeSeparations.lean](../../Reseaux/EdgeSeparations.lean), [Pavages/RectangleSeparations.lean](../../Pavages/RectangleSeparations.lean), [Pavages/SimplicityCriteria.lean](../../Pavages/SimplicityCriteria.lean).

## Provenance et lectures
B02 (5.21), (5.23), B24. Voir [BIBLIOGRAPHIE.md](../../BIBLIOGRAPHIE.md) (degrés de lecture rapportés). [ETUDE-086](../ETUDES/ETUDE-086.md) ; [ETUDE-114](../ETUDES/ETUDE-114.md) ; [ETUDE-116](../ETUDES/ETUDE-116.md) ; [ETUDE-117](../ETUDES/ETUDE-117.md) ; [BILAN-092](../BILANS/BILAN-092.md) ; [BILAN-117](../BILANS/BILAN-117.md).

## Notices détaillées (extraits datés)

Les extraits suivants sont des témoignages documentaires historiques sélectionnés ; leur état de livraison ou validation locale est celui de leur rédaction, remplacé par l’état global 119e rapporté. Les énoncés exacts et leurs preuves restent dans Lean. Les propositions restent des propositions ; les correctifs et confirmations complets sont accessibles dans le registre archivé.

### Extrait L748–810

#### 087 — III.1a, installation proposée à la vérification
VertexSeparators.lean : vertexBoundary, mem_vertexBoundary, vertexBoundary_disjoint, vertexBoundary_subset_iff ; componentVertices, mem_componentVertices_iff, componentVertices_subset, componentVertices_nonempty, componentVertices_disjoint, vertexBoundary_componentVertices_subset ; IsVertexConnected, isVertexConnected_mono. En particulier la frontière extérieure du support ambiant d'une composante du graphe induit sur S est contenue dans le complément de S. Preuves indépendantes de la planéité et de la théorie électrique. Aucun nouveau résultat géométrique à cette étape.
Réciproque : l'adjonction d'un carré 33×33 au témoin parfait simple 32×33 donne un pavage parfait composé à dix pièces ; son graphe simple complété reste isomorphe à celui du témoin, car seuls les supports polaires s'étendent et l'arête polaire initiale est absorbée par la complétion. Déduction mathématique, isomorphisme à formaliser et contre-exemple conditionnel au sens direct. Le prolongement de composantes aux croisements demande une analyse supplémentaire. Piste de réciproque sous absence de croisements et absence d’arête polaire initiale : une sous-dissection rectangulaire parfaite non triviale possède au moins un sommet horizontal strictement intérieur ; sans croisement ses composantes intérieures ne touchent aucune pièce extérieure. Seules ses deux composantes de bord horizontal peuvent être partagées. Si aucune pièce extérieure ne possède de sommet hors de ces deux composantes, toutes les pièces extérieures ont le même côté, égal à la hauteur du sous-rectangle ; il y en a au plus une, et le rectangle global a alors cette hauteur. Elle serait une arête polaire initiale. Sinon, supprimer les deux composantes de bord sépare les sommets intérieurs des sommets extérieurs. Preuve géométrique et formalisation encore à établir. Ne pas annoncer une équivalence non justifiée. 3.5 non approuvée. Validation 087 en attente du retour terminal.


#### 087 — Confirmation formelle reçue avant 088
Le journal transmis indique Built Reseaux.VertexSeparators, LAKE_BUILD=OK, AUDIT=OK, 623 déclarations, axiomes usuels uniquement, code 0. 88 modules. Les douze déclarations de 087 sont validées. Aucun nouveau résultat géométrique.

#### 088 — III.1b, en attente de validation
InducedComponents.lean : componentVertices_connected (connexité du graphe induit sur le support ambiant d'une composante), not_adj_componentVertices (absence d'arête ambiante entre deux composantes distinctes du même graphe induit), exists_distinct_induced_components (si S non vide et le graphe induit non connexe), exists_induced_component_avoiding_adjacent (sous ces hypothèses, pour deux sommets adjacents a,b dans le graphe ambiant, une composante ne contient ni a ni b et une autre composante existe). Ce dernier résultat prépare la complétion polaire, sans la définir. Aucun résultat de 3-connexité encore formalisé. III.6 suspendue, 3.5 non approuvée.


#### 088 — Confirmation formelle reçue avant 089
Le journal indique Built Reseaux.InducedComponents, LAKE_BUILD=OK, AUDIT=OK, code 0 : 89 modules et 627 déclarations auditées, axiomes usuels. Les quatre théorèmes de 088 sont validés ; III.1 achevée.

#### 089 — III.2 et III.3a, validation en attente
BoundaryExtrema.lean : exists_boundary_extrema, boundary_eq_pair_of_card_le_two. Pour C fini non vide et tout sommet de C ayant un voisin strictement plus bas et un strictement plus haut selon f dans un ordre linéaire, choisir les extrema sur C puis leurs voisins. Ils sont extérieurs et encadrent strictement toutes les valeurs sur C. Si la frontière est contenue dans un finset S de cardinal ≤ 2, elle est égale à S et à la paire des deux voisins. Aucune hypothèse de connexité.
ComponentBounds.lean : componentSupportGraph, componentSupportGraph_adj, component_exists_lower_neighbor, component_exists_upper_neighbor, component_boundary_eq_pair. Application via existence d'arêtes entrantes/sortantes et stricte positivité des courants géométriques. Pas d'hypothèse de perfection.
VerticalSections.lean : Tiling.IsRegularAbscissa, Tiling.regular_abscissa_strict, Tiling.exists_tile_above_height, Tiling.exists_tile_below_height, HorizontalSides.exists_tile_above_side, HorizontalSides.exists_tile_below_side. À x dans [0,W] et h dans [0,H), parmi les pièces dont la projection contient x et dont le sommet est > h, prendre une pièce de hauteur inférieure minimale. Cette famille est non vide par couverture du point à hauteur (h+H)/2. Si cette hauteur inférieure est > h, un point à hauteur intermédiaire entre h et min(H, hauteur inférieure) contredit la minimalité par recouvrement. Version duale par maximum. À abscisse régulière, la pièce trouvée au-dessus d'un côté supérieur ne peut empiéter sur l'intérieur de la pièce initiale ; si elle commence strictement plus bas, prendre une hauteur intermédiaire entre le maximum des deux hauteurs inférieures et la hauteur du côté. Les deux intérieurs contiendraient le même point. Les côtés se rencontrent donc et component_eq_of_intersection identifie leurs composantes. Version duale analogue. Aucune simulation. III.3b (sections pleines) et III.4–III.5 restent à faire ; III.6 suspendue, 3.5 non approuvée.


#### 089 — Confirmation formelle reçue avant 090
Journal : BoundaryExtrema, ComponentBounds, VerticalSections compilés ; LAKE_BUILD=OK, AUDIT=OK, code 0, 92 modules et 640 déclarations auditées, axiomes usuels uniquement. Avertissement ComponentBounds.lean:53:2 « Try this: » sans détail de la suggestion dans le journal transmis ; aucune correction automatique. Validation formelle de 089 acquise ; maintenance de style à examiner.

#### 090 — III.3b et III.4, validation en attente
IncidentSections.lean (8 déclarations) : incidentTiles, incidentRegion, mem_incidentRegion, incident_endpoints, componentPotential_mem_Icc, incident_tile_band, incident_endpoint_internal, incident_section_full. Pour C avec frontière contenue dans {a,b} et toutes ses hauteurs strictement entre celles de a,b, toute pièce incidente est dans la bande. Toute extrémité incidente de hauteur strictement intérieure appartient à C. À abscisse régulière x, si une pièce sélectionnée contient (x,z) et y≥z dans la bande, prendre une pièce sélectionnée de sommet maximal parmi celles dont la projection contient x et dont le bas est ≤y. Si son sommet <y, son voisin supérieur touche une composante intérieure sélectionnée, appartient donc aussi à la famille admissible, et a un sommet plus haut : contradiction. Pour y<z, dual par minimum des hauteurs inférieures. Pas de perfection.
IncidentRegion.lean (9 déclarations) : incidentRegion_isCompact, exists_regular_abscissa_between, incident_section_full_all, incidentRegion_eq_product, support_subset_incidentRegion, incidentRegion_singleton_connected, incidentRegion_connected, incidentRegion_eq_rectangle, incidentRegion_rectangular_of_small_boundary. Pour toute abscisse x dans la projection d'une pièce choisie, tout voisinage de x rencontre un intervalle ouvert intérieur à cette pièce, donc une abscisse régulière (ensemble exceptionnel fini). La section horizontale à hauteur y de la région compacte est fermée ; passage à la fermeture. La région est le produit de sa projection horizontale par l'intervalle de hauteurs. Tous les carrés incidents à un sommet rencontrent son support connexe, inclus dans la réunion. Pour deux sommets adjacents, leurs régions incidentes ont un carré commun. La connexité du graphe induit sur C entraîne donc celle de la réunion par iUnion_of_reflTransGen. La projection est compacte connexe, intervalle fermé non dégénéré grâce à la largeur positive d'une pièce. Avec 089, toute partie connexe non vide évitant les pôles à frontière extérieure incluse dans au plus deux sommets fournit un rectangle positif. La conversion en IsComposite exige encore cardinal ≥2 et sous-famille propre ; III.5 à suivre. III.6 suspendue et 3.5 non approuvée.


#### 090 — Retour de compilation
IncidentSections compilé, huit #print axioms usuels. IncidentRegion : échecs change (carrier et produit non définitionnellement égaux) aux lignes 15 et 140, inférence de famille à 193 ; avertissements letI à 122 et 170. sorryAx dans les diagnostics des preuves en échec et dépendantes, aucun audit global réussi. Dernier état intégralement audité 089 (92 modules, 640 déclarations).

#### 090b — Correction soumise à validation
Égalité explicite par extensionnalité et logique, puis réécriture avant les lemmes de produit. Argument s := F de IsConnected.iUnion_of_reflTransGen explicite. let remplace letI dans deux preuves IncidentRegion et une preuve ComponentBounds (ligne 53 de 089). Aucun énoncé ni définition modifiés, aucune nouvelle déclaration. Audit incrémental demandé ; validation en attente. III.6 suspendue, 3.5 non approuvée.


#### 090b — Retour de compilation
ComponentBounds et IncidentSections compilés, axiomes usuels. IncidentRegion : six déclarations aux axiomes usuels, erreur à la ligne 205 (ReflTransGen.mono exige les deux sommets explicites), sorryAx dans trois déclarations dépendantes, quatre avertissements (mem_setOf_eq déprécié, <;> inutile). Aucun audit global réussi.

#### 090c — Correction technique
Arguments c d explicites de ReflTransGen.mono ; mem_ofPred_eq et séquencement simple. Aucune modification des énoncés ni des définitions, aucune nouvelle déclaration. Audit en attente. Dernier état global validé 089. III.6 suspendue, 3.5 non approuvée.


#### 090c — Confirmation formelle reçue avant 091
Journal transmis : Built Pavages.IncidentRegion, Build completed successfully (8802 jobs), LAKE_BUILD=OK, AUDIT=OK, 657 déclarations, axiomes usuels uniquement, code 0. 94 modules. III.1–III.4 validées. Aucun avertissement propre signalé dans le journal 090c. Les neuf déclarations d'IncidentRegion et les huit d'IncidentSections sont validées, de même que les corrections de style de 090b/c.

#### 091 — III.5, en attente de validation
IncidentComposite.lean : component_exists_incident_tile, exists_two_incident_tiles, isComposite_of_small_component_boundary, exists_tile_not_incident_of_outside. La réunion rectangulaire incidente ne suffit pas à IsComposite sans prouver la propreté : l'existence d'une pièce omise est explicitement requise. Chaque sommet intérieur fournit deux pièces distinctes ; un sommet extérieur à la famille et à sa frontière fournit une pièce omise. Aucune perfection nécessaire.
PolarCompletion.lean : component_edgePair_injective, componentSupportGraph_card_edgeSet, three_lt_card_components, component_compl_nonempty, componentSupportGraph_not_adj_poles, completedComponentGraph, completedComponentGraph_edgeSet, completedComponentGraph_adj, completedComponentGraph_adj_poles, completedComponentGraph_induce_eq, completedComponentGraph_card_edgeSet, completedComponentGraph_three_connected. Pour T parfait non trivial, la borne d'ordre neuf et l'injection des pièces dans les arêtes du support simple imposent >3 sommets. Si une arête polaire initiale existe, une composante après suppression des deux pôles donne un sous-rectangle propre (la pièce polaire est omise), contradiction à IsSimple. Après complétion, en cas de déconnexion par suppression de moins de trois sommets, une composante évite les deux pôles adjacents, sa frontière est contenue dans les sommets supprimés ; une autre composante fournit un sommet extérieur à la région et à la frontière. Le graphe induit sur la composante évitant les pôles est inchangé par complétion, donc le théorème géométrique donne une sous-dissection rectangulaire propre. Contradiction. La cardinalité n+1 découle de l'injectivité des paires et de l'insertion d'une arête nouvelle. Résultats proposés, non encore compilés. Pas de classification, pas de réciproque, pas de plongement ni dualité. III.6 suspendue, 3.5 non approuvée.


#### 091b — Correction de III.5
091 : IncidentComposite compilé ; les quatre #print axioms sont conformes. PolarCompletion : échec ligne 24 (valeurs absolues des côtés encore présentes) et ligne 162 (application de mem_edgeSet sans graphe explicite). Les occurrences de sorryAx sont des diagnostics de l'échec, non des acquis. Pas de nouvel audit global. 091b réécrit séparément les courants puis les valeurs absolues grâce à side_pos ; convertit l'appartenance à edgeFinset puis à edgeSet en adjacence par réécriture. Aucun changement des énoncés. Seul PolarCompletion.lean est modifié. Validation 091b en attente ; objectif 96 modules et 673 déclarations. III.6 suspendue, 3.5 non approuvée.


#### 091c — Correction résiduelle de III.5
091b : mem_edgeSet corrigé, aucun avertissement signalé ; échec résiduel ligne 22, rw ne trouve pas le courant sous application lambda dans hij. 091c : change réduit explicitement cette application, puis rw avec indices explicites et side_pos. Aucun énoncé modifié. Seul PolarCompletion.lean change. Pas de nouvel audit global à ce stade ; sorryAx diagnostiques non acquis. Objectif 96 modules et 673 déclarations. III.6 suspendue, 3.5 non approuvée.


#### 092 — Validation finale de III.1 à III.5
091c : PolarCompletion compilé ; audit global 673 déclarations, axiomes usuels uniquement, code 0. Les résultats de 091 et leurs dépendances sont acquis, dont completedComponentGraph_three_connected, completedComponentGraph_card_edgeSet et componentSupportGraph_not_adj_poles. III.6 suspendue ; 3.5 non approuvée. Voir BILAN-092.md. 092 documentaire, sans nouvel audit.

### Extrait L1968–1980

#### 115 — Candidat groupé III.6a et III.6c (fondations)
66 déclarations : Reseaux/EdgeSeparations.lean (18), Pavages/PartialComponents.lean (32), Pavages/PartialNetwork.lean (16). Frontière commune, symétrie par complément, choix du côté évitant une arête, séparation créée par deux parallèles et deux autres indices, absence d’adjacence entre parties exclusives, ajout d’une adjacency existante sans changement du support simple. Coupures sélectionnées monotones, cas vide/total sur les abscisses, intervalles par successeur min, affectation par dernier début ≤ abscisse gauche, existence et unicité, inclusion du côté et égalité si intérieurs relatifs se recouvrent dans une même composante. Projection, courant égal au côté, absence de boucle, pôles distincts et injectivité des paires sous perfection, complétion indexée. Candidat non compilé par l’assistant ; audit local à confirmer. Réciproque naïve pour pavages, caractérisation des séparations par 3-connexité, connexité du réseau partiellement scindé, équivalences des réseaux vide/total et caractérisation géométrique restent ouvertes. Référence scientifique ETUDE-114, B02 §5. Aucun code externe incorporé.


#### 115b — Correction de 115
115 : 17/18 déclarations de EdgeSeparations acceptées individuellement avec axiomes autorisés ; erreur de résolution de `.symm` dans la dernière. PartialComponents : lancement Lean impossible (ENOMEM) ; PartialNetwork non atteint. 115b : preuve directe par les deux orientations de Network.Adj, énoncé inchangé ; compilation des trois modules séquentiellement, audit global seulement après succès. Dernier état global validé rapporté : 112b. Aucun nouvel énoncé.


#### 116 — Confirmation 115b et candidat groupé
115b validé selon retour utilisateur : 117 modules, 1002 déclarations, axiomes usuels ; builds ciblés puis audit global en 19 s (8825 jobs). 116 : 8 modules, 150 déclarations candidates : EdgeVertexConnectivity (11), PartialRefinement (30), PartialConnectivity (20), PartialCutGeometry (13), PartialEdgeConnectivity (8), TileFamilies (35), PartialSeparatingSections (16), RectangularFamilies (17). Énoncés centraux : séparation ⇒ composition (perfection), simplicité ⇒ absence de séparation pour toute résolution et 3-connexité ; équivalence séparations/3-connexité sous hypothèses de simplicité du réseau et incidences ; géométrie préparatoire de la réciproque. Voir ETUDE-116. Aucune validation Lean avant retour de l’audit. Ancien REPRISE archivé ci-dessous.

##### Archive REPRISE avant 116

### Extrait L2032–2053

#### 116b — Corrections du lot 116
116 : trois modules échoués (EdgeVertexConnectivity, PartialRefinement, TileFamilies), cinq non compilés en raison des dépendances ; aucun audit global. 116b : induction à extrémité variable, construction explicite de Connected et appartenance à la composante ; arguments Sigma explicites et égalité définitionnelle des supports ; type explicite de FamilyRegularFull. Suppression des push_neg dépréciés dans les trois fichiers corrigés. Aucun changement de définition ni d’énoncé ; 150 déclarations candidates maintenues. Validation 115b (1002 déclarations) reste la référence avant nouvel audit.


#### 116c — Corrections résiduelles du lot 116
116b : PartialRefinement, TileFamilies, PartialConnectivity, PartialCutGeometry compilés (98 déclarations) ; EdgeVertexConnectivity et RectangularFamilies en échec, deux modules bloqués ; audit non lancé. 116c : construction directe de Connected, points extrêmes explicitement typés dans familyRectangle_tile_bounds et correction des avertissements. Aucun changement de définition ni d’énoncé. 150 déclarations candidates maintenues ; dernier audit 115b (1002).


#### 116d — Correction du constructeur Connected
116c : cinq modules compilés (115 déclarations), EdgeVertexConnectivity en échec, deux modules bloqués ; audit non lancé. 116d : preuve de préconnexité séparée, champs nommés de Connected. Aucun changement de définition ni d’énoncé. 150 déclarations candidates maintenues ; dernier audit 115b (1002).


#### 116e — Conservation de l’hypothèse existentielle
116d : sept modules compilés (134 déclarations), dernier module en échec sur htwo ; audit non lancé. 116e : extraction de la non-vacuité dans une preuve auxiliaire, conservation de htwo. Aucun changement de définition ni d’énoncé. 150 déclarations candidates maintenues ; dernier audit 115b (1002).


116e confirmé par le journal local : build et audit OK, 1152 déclarations, axiomes usuels ; 125 modules. Caractérisation complète toujours ouverte.


#### 117 — Réciproque candidate
116e validé (125 modules, 1152 déclarations). 117 : 44 déclarations candidates dans RectangleBoundary (13), RectangleCrossings (11), RectangleSeparations (12), SimplicityCriteria (8). Énoncés cibles : exists_partial_edgeSeparation_of_composite sans perfection ; composite_iff_exists_partial_edgeSeparation et simple_iff_all_partial_no_edgeSeparation sous perfection ; critère par 3-connexité et absence de pièce de pleine hauteur sous 1<n. Aucun nouvel acquis formel avant audit. Voir ETUDE-117.md.

### Extrait L2105–2110

#### 117b — Correction de RectangleCrossings
117 : RectangleBoundary compilé, RectangleCrossings en échec sur inférence du point p, deux modules bloqués. Correction explicite du point et suppression des tactiques inutilisées. Aucun changement d’énoncé ; audit à confirmer. La formalisation du contre-exemple particulier est proposée au report, sans conditionner la clôture de III.6.


117b confirmé par journal local : 129 modules, 1196 déclarations, axiomes usuels. Les deux implications de la caractérisation indexée sont formellement validées ; contre-exemple particulier non formalisé, report proposé.

## Accès aux détails historiques
Les énoncés détaillés, hypothèses, noms de lemmes, tentatives et correctifs sont conservés sans perte dans le registre original (archive locale : `Archives/Avant-transition-01/THEOREMES.md`). Les numéros de ligne suivants désignent ce fichier figé. Les intitulés « candidat » ou « à confirmer » sont des états passés, non l’état 119e.

- L748 : 087 — III.1a, installation proposée à la vérification
- L753 : 087 — Confirmation formelle reçue avant 088
- L756 : 088 — III.1b, en attente de validation
- L760 : 088 — Confirmation formelle reçue avant 089
- L763 : 089 — III.2 et III.3a, validation en attente
- L769 : 089 — Confirmation formelle reçue avant 090
- L772 : 090 — III.3b et III.4, validation en attente
- L777 : 090 — Retour de compilation
- L780 : 090b — Correction soumise à validation
- L784 : 090b — Retour de compilation
- L787 : 090c — Correction technique
- L791 : 090c — Confirmation formelle reçue avant 091
- L794 : 091 — III.5, en attente de validation
- L799 : 091b — Correction de III.5
- L803 : 091c — Correction résiduelle de III.5
- L807 : 092 — Validation finale de III.1 à III.5
- L855 : 087–092 — III (orientation 3.3) : partie active achevée
- L1968 : 115 — Candidat groupé III.6a et III.6c (fondations)
- L1972 : 115b — Correction de 115
- L1976 : 116 — Confirmation 115b et candidat groupé
- L2032 : 116b — Corrections du lot 116
- L2036 : 116c — Corrections résiduelles du lot 116
- L2040 : 116d — Correction du constructeur Connected
- L2044 : 116e — Conservation de l’hypothèse existentielle
- L2051 : 117 — Réciproque candidate
- L2105 : 117b — Correction de RectangleCrossings

## VIII.3 — validé en 142b
Critère géométrique exact pour tout Tiling, sans hypothèse de perfection : `Tiling.isSimple_iff_cornerTest`, transfert `Tiling.isSimple_iff_natCornerTest` aux données naturelles représentant les pièces. Au plus n² couples de coins ; boîte admissible classée par contenu/séparé, toutes pièces ou une seule. Tests positif et négatif, certification de la simplicité du 112×112. Voir [ETUDE-142](../ETUDES/ETUDE-142.md). La simplicité du 32×33 est déjà validée indépendamment ; ni minimalité ni classification du carré ordre 21.

Validation globale 142b confirmée.

## VIII.5 — validé en 144a
Invariance du critère de coins par réindexation ; simplicité des indices 2 et 4 de la famille large. Aucune affirmation générale de simplicité. Voir ETUDE-144.
