# Planéité et plongements

État 119e, consolidé en transition 121. T03 et T10 (partiels).

**Statut :** énoncés présents dans les sources, validation formelle globale 119e rapportée ; ni recompilation ni nouvelle revue conceptuelle/mathématique exhaustive. Les formulations ci-dessous sont des synthèses ; consulter les signatures exactes. Les études et décisions historiques ne valent pas validation indépendante.

## Acquis et portée
118c : arcs simples indexés sans boucle ; pistes verticales et contractions horizontales, planéité de toutes résolutions et complétions polaires sans perfection. 119e : E×Bool, α renversement, σ rotation, φ=σ∘α, quotients SameCycle, Realizes (labels surjectifs à fibres exactes), dual involutif, connexité, Euler entier, ABᵀ=0 par télescopage ; IsIncidenceDual ⇔ carte connexe et χ=2 pour labels exacts. BILAN-118/119, ETUDE-118/119. Correspondance dessin-carte et réalisation commune des réseaux géométriques non prouvées ; critères Whitney/Mac Lane, classification surfaces et dessins avec boucles différés. Ne pas confondre dessin, carte et dualité d’incidence. Clôture du périmètre utile, pas d’une théorie exhaustive.

## Limites et distinctions
`realizes_dual_iff` suppose les étiquettes exactes des deux réalisations et exprime dualité d’incidence iff connexité et Euler 2 ; aucune réalisation de surface n’en découle. Dessins sans boucle ; cartes avec boucles/parallèles. Correspondance dessin-carte non démontrée.

## Correspondances Lean
`partialCompletedNetwork_isPlaneDrawable`, `RotationMap.realizes_dual_iff`, `RotationMap.canonical_dual_iff`.

Modules structurants : [Reseaux/PlaneDrawings.lean](../../Reseaux/PlaneDrawings.lean), [Reseaux/TrackContraction.lean](../../Reseaux/TrackContraction.lean), [Pavages/PolarPlaneDrawings.lean](../../Pavages/PolarPlaneDrawings.lean), [Reseaux/RotationMaps.lean](../../Reseaux/RotationMaps.lean), [Reseaux/MapIncidence.lean](../../Reseaux/MapIncidence.lean), [Reseaux/MapDuality.lean](../../Reseaux/MapDuality.lean).

## Provenance et lectures
B02, B08, B24 ; ETUDE-118/119. Voir [BIBLIOGRAPHIE.md](../../BIBLIOGRAPHIE.md) (degrés de lecture rapportés). [ETUDE-118](../ETUDES/ETUDE-118.md) ; [ETUDE-119](../ETUDES/ETUDE-119.md) ; [BILAN-118](../BILANS/BILAN-118.md) ; [BILAN-119](../BILANS/BILAN-119.md).

## Notices détaillées (extraits datés)

Les extraits suivants sont des témoignages documentaires historiques sélectionnés ; leur état de livraison ou validation locale est celui de leur rédaction, remplacé par l’état global 119e rapporté. Les énoncés exacts et leurs preuves restent dans Lean. Les propositions restent des propositions ; les correctifs et confirmations complets sont accessibles dans le registre archivé.

### Extrait L2112–2114

#### 118 — Plongements candidats
117b validé (129 modules, 1196 déclarations). 118 : 127 déclarations dans huit modules. Arcs simples, restrictions et ajout indexé ; dessin par hauteur ; layout de pistes, contraction locale et composition finie ; dessin dans une boîte et arc extérieur. Objectifs partialNetwork_isPlaneDrawable, partialCompletedNetwork_isPlaneDrawable. Audit à confirmer. BILAN-117 clôt III.6 ; certification du contre-exemple particulier proposée au report.

### Extrait L2161–2173

118b : correction de portée des paramètres de dessin (include D/L) dans trois théorèmes ; aucun changement de définition ni de conclusion. Lot 118 : 127 déclarations candidates, audit à confirmer.


118c : choix classique explicite dans contractionData (élimination de Exists vers Type) ; transport explicite des appartenances dans addExteriorPolarEdge. Énoncés inchangés ; validation à confirmer.


118c confirmé par journal local : 137 modules, 1323 déclarations, axiomes usuels. Planéité des réseaux partiellement scindés et complétés validée ; cartes et dualité topologique encore ouvertes.


119 candidat : 106 déclarations. Cartes orientées à arêtes indexées (Dart, RotationMap, PermutationOrbits), dual involutif, relabellisations exactes, connexité, orthogonalité par somme sur demi-arêtes, Euler et critère de dualité d’incidence conditionnel aux labels exacts. Aucune équivalence topologique revendiquée. Audit à confirmer.

### Extrait L2223–2239

119b : correction de classOf_eq_iff (arguments explicites du setoid et de Quotient.sound). Énoncés et 106 déclarations inchangés ; audit à confirmer.


119c : MapDarts compilé en 119b ; correction des deux preuves de cibles de demi-arêtes dans RotationMaps, sans simplification récursive. Énoncés et 106 déclarations inchangés ; audit à confirmer.


119d : MapDarts et RotationMaps compilés ; corrections de MapConnectivity (conversions et orientation inverse) et MapIncidence (somme finie et Nat.card). Énoncés inchangés, audit à confirmer.


119e : quatre modules compilés (100 déclarations) ; correction de la construction Connected et réemploi du lemme de connexité existant, suppression des branches inutilisées. Énoncés inchangés, audit à confirmer.


119e confirmé par journal local : 142 modules, 1429 déclarations, axiomes usuels. Cartes combinatoires et lien d’incidence validés ; correspondance géométrique et critères topologiques généraux non démontrés.


120 documentaire : clôture de P dans son périmètre utile ; correspondance dessin-carte, critères topologiques généraux et autres extensions différés. Aucun nouveau théorème. Dernier audit 119e : 1429 déclarations. VI proposée, non engagée ; voir BILAN-119.

## Accès aux détails historiques
Les énoncés détaillés, hypothèses, noms de lemmes, tentatives et correctifs sont conservés sans perte dans le registre original (archive locale : `Archives/Avant-transition-01/THEOREMES.md`). Les numéros de ligne suivants désignent ce fichier figé. Les intitulés « candidat » ou « à confirmer » sont des états passés, non l’état 119e.

- L2112 : 118 — Plongements candidats

Voir également lignes 2112–2239, dont les confirmations 118c et 119e, et le bilan 120.

## VIII.4 — validé en 143a
Certificat exact de labels par représentants et distances, complet sur types finis ; unicité conditionnelle d’une rotation à labels fixés. Exemples marqués 32×33 et 112×112, deux rotations du même réseau à trois parallèles (Euler 2 et 0). Reconstruction depuis les quotients canoniques, pas de réalisation topologique générale. Voir ETUDE-143.
