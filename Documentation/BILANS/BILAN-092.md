# Bilan 092 — Orientation III (3.3)

## Validation
Reprise critique 085–086, accord utilisateur avant 087. III.6 (réciproque) ensuite suspendue à la demande de l'utilisateur ; 3.5 non approuvée. Directive : regrouper les étapes lorsque pertinent. Dernier audit intégral : 091c, transmis par l'utilisateur, Lean 4.33.1, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474, build 8804 jobs, LAKE_BUILD=OK (76s), AUDIT=OK : 673 déclarations, axiomes usuels uniquement, code 0. 96 modules : Pavages 48, Reseaux 46, Topologie 2. Depuis 084b : +9 modules, +62 déclarations (définitions et théorèmes). 092 ne modifie aucune source Lean et ne constitue pas un nouvel audit.

## Acquis et dépendances
- III.1 (087–088) : Reseaux/VertexSeparators.lean et InducedComponents.lean. Frontière extérieure, support ambiant, k-connexité finie (plus de k sommets ; suppression de moins de k sommets), composante évitant deux sommets adjacents. Réutilisation des graphes induits de Mathlib.
- III.2 (089) : Reseaux/BoundaryExtrema.lean et Pavages/ComponentBounds.lean. Extrema dans un ordre linéaire et frontière de deux sommets encadrant strictement les potentiels internes.
- III.3 (089–090c) : Pavages/VerticalSections.lean et IncidentSections.lean. Voisinage vertical et sections pleines régulières, sans perfection.
- III.4 (090c) : Pavages/IncidentRegion.lean. Compacité, passage aux abscisses critiques, produit, connexité et rectangle non dégénéré.
- III.5 (091c) : Pavages/IncidentComposite.lean et PolarCompletion.lean. Critère de composition, complétion polaire abstraite, cardinalités et 3-connexité nécessaire.

## Énoncés centraux validés
Dans Theorie.Pavages.HorizontalSides :
- incidentRegion_rectangular_of_small_boundary : C non vide, graphe induit connexe, sans les deux pôles ; frontière contenue dans un Finset S de cardinal ≤ 2. Il existe deux sommets a,b de potentiels strictement ordonnés et l<r tels que la frontière soit {a,b} et la réunion des pièces incidentes soit Icc l r ×ˢ Icc (potentiel a) (potentiel b). Aucun besoin de perfection ni de planéité.
- isComposite_of_small_component_boundary : mêmes hypothèses, plus existence d'une pièce hors de la famille incidente ; T.IsComposite.
- component_edgePair_injective et componentSupportGraph_card_edgeSet : sous perfection, paires d'extrémités injectives et n arêtes.
- componentSupportGraph_not_adj_poles : perfection, simplicité, 1<n ; aucune arête initiale entre les pôles.
- completedComponentGraph_card_edgeSet : mêmes hypothèses ; n+1 arêtes.
- completedComponentGraph_three_connected : mêmes hypothèses ; IsVertexConnected (completedComponentGraph T) 3.

## Portée et limites
La démarche de 086 est inspirée des relations entre composition et séparateurs dans B02 (5.21–5.23), mais la preuve formalisée est directe : extrema, sections verticales, fermeture et connexité. Elle n'utilise ni plongement planaire, ni dualité, ni reconstruction depuis un graphe. Le graphe des composantes horizontales fermées (contacts ponctuels compris) reste distinct du graphe des niveaux et des conventions de résolution de croisements.

L'implication inverse n'est ni démontrée ni revendiquée. Le scénario discuté avant 087, adjonction d'un carré de pleine hauteur au 32×33, montre sur papier pourquoi l'arête polaire peut perdre sa multiplicité dans le support simple ; le contre-exemple et l'isomorphisme correspondant ne sont pas formalisés. Même en excluant l'arête polaire initiale, les prolongements de composantes à travers des contacts ponctuels doivent être étudiés avant de proposer une caractérisation. III.6 suspendue : revoir littérature, conventions, hypothèses avant implantation. Pas de changement silencieux des définitions.

## Perspectives à soumettre à décision
3.5 : classification d'ordre neuf. La simplicité à neuf pièces et les résultats de III donnent un nouveau point de départ combinatoire ; réduction candidate au complément de P6 et analyse des choix polaires, puis distinction entre classification électrique et géométrique modulo équivalence. Aucun de ces résultats de classification n'est validé. 3.5 non approuvée : ne pas engager avant accord. 3.1 (existence à rapport prescrit/T14) et 3.2 (planéité, reconstruction, dualité/T10) demeurent ouvertes. Recommandation : nouvelle conversation à cette frontière naturelle, en transmettant REPRISE.md et, au besoin, BILAN-092.md ; relire METHODOLOGIE.md et les études avant toute nouvelle implantation.

## Maintenance
Les échecs intermédiaires 090, 090b, 091, 091b sont résolus par 090c et 091c. Pas de sorryAx accepté. Les diagnostics partiels ne sont pas des validations globales. Conserver les journaux et la documentation historique. 092 : consolidation seule ; pas de modification de dépendance, de cache, ni de source.
