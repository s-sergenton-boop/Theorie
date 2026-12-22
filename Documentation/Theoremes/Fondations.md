# Fondations et réseaux géométriques

État 119e, consolidé en transition 121. T01, T02, T03, T04, T05, T06, T08, T09, T11, T12.

**Statut :** énoncés présents dans les sources, validation formelle globale 119e rapportée ; ni recompilation ni nouvelle revue conceptuelle/mathématique exhaustive. Les formulations ci-dessous sont des synthèses ; consulter les signatures exactes. Les études et décisions historiques ne valent pas validation indépendante.

**Actualisation E7 :** état scientifique courant 189, IX.J.3 validée en P3 ; les notices historiques conservent leur portée datée. Voir [état de référence](../ETAT-REFERENCE.md).

## Acquis et portée
Tiling W H n : carrés fermés positifs axiaux, intérieurs disjoints, recouvrement exact. Aire/énergie, Kirchhoff niveaux/composantes. Dirichlet et transposition ⇒ W/H, x/H, y/H, côtés/H rationnels. Intégralité iff côtés intégraux ; unique échelle positive donnant côtés entiers PGCD 1 (pas forcément PGCD W,H). IsPerfect = injectivité côtés ; B02 ajoute 1<n. IsComposite = sous-famille propre ≥2 pièces de réunion rectangulaire. Certificats primitifs 32×33 ordre9 et 112×112 ordre21. PackedTiling.Equivalent : homothétie positive, réindexation, réflexion, transposition ; invariants ordre/perfection/carré ; représentants primitifs, pas de canonisation. Network V E : tail/head, indices, boucles/parallèles, conductances unitaires, incidence A, L=AAᵀ. Accès à frontière ⇒ unicité et inversibilité réduit ℝ ℚ, extension rationnelle. Topologie/IntersectionGraph : composantes des unions finies de fermés connexes ↔ graphe d’intersection. HComponent : côtés horizontaux fermés, contacts ponctuels inclus, supports segments, pôles distincts, courant=côté>0, pas de boucle ; perfection ⇒ paires d’extrémités injectives. Divergence 0 interne, ±W aux pôles, flux = longueur. Chemins haut vers tout sommet vers bas. Projection surjective LevelNetwork conserve pôles, extrémités, courant et énergie, divergence agrégée.

## Limites et distinctions
Les composantes fermées, les niveaux et les scissions sont distincts. T03 ne garantit pas la normalité au sens complet de B02. Exemple 112×112 : perfection, primitivité et simplicité (142b) ; minimalité et unicité non formalisées.

## Correspondances Lean
`Tiling.area_eq_sum`, `area_eq_sum_via_energy`, `scale_isPerfect_iff`, `Tiling.normalized_rational`, `primitive_scale_unique`, `componentUnion_eq_connectedComponentIn`.

Modules structurants : [Pavages/Basic.lean](../../Pavages/Basic.lean), [Pavages/Area.lean](../../Pavages/Area.lean), [Pavages/Scaling.lean](../../Pavages/Scaling.lean), [Pavages/Rational.lean](../../Pavages/Rational.lean), [Pavages/Primitive.lean](../../Pavages/Primitive.lean), [Pavages/Equivalence.lean](../../Pavages/Equivalence.lean), [Pavages/ComponentKirchhoff.lean](../../Pavages/ComponentKirchhoff.lean), [Pavages/LevelProjection.lean](../../Pavages/LevelProjection.lean), [Topologie/IntersectionGraph.lean](../../Topologie/IntersectionGraph.lean), [Reseaux/ReducedLaplacian.lean](../../Reseaux/ReducedLaplacian.lean).

## Provenance et lectures
B01, B02 §§1–2, B03, B07, B09–B10. Voir [BIBLIOGRAPHIE.md](../../BIBLIOGRAPHIE.md) (degrés de lecture rapportés). .

## Notices détaillées (extraits datés)

Les extraits suivants sont des témoignages documentaires historiques sélectionnés ; leur état de livraison ou validation locale est celui de leur rédaction, remplacé par l’état global 119e rapporté. Les énoncés exacts et leurs preuves restent dans Lean. Les propositions restent des propositions ; les correctifs et confirmations complets sont accessibles dans le registre archivé.

### Extrait L30–56

#### Bibliothèque validée jusqu'à 020 (23 modules, 134 déclarations auditées)
Namespaces Theorie.Pavages et Theorie.Reseaux. Tous les résultats ci-dessous compilés ; audit OK en 020. Avertissement non bloquant : DecidableEq V inutilisé dans reducedLaplacian_transpose.
##### Pavages
- Basic : rectangle, Square (carrier, interior, area), Tiling, IsPerfect ; area_pos, interior_subset_carrier, tile_subset, side_ne, order_pos.
- Bounds : coord_bounds, side_le_width/height, tile_area_le, tiles_separated.
- Area : volumes du rectangle et des carrés ouverts/fermés, mesurabilité, rectangle_eq_iUnion, area_eq_sum (T01, mesure de Lebesgue).
- Scaling : Square.scale, Tiling.scale, appartenance et aire, scale_side, scale_isPerfect_iff (T02).
- Trivial : Tiling.single, order_one_isPerfect, single_carrier_eq, order_one_origin/dimensions, nonempty_tiling_one_iff.
- Slices : HorizontalActive, IsRegularHeight, horizontalClosed/Open/Length ; recouvrement/disjonction/mesure, horizontal_length_eq_sum.
- CriticalLevels : exists_regular_neighbors, startingLength/endingLength, level_balance, boundary_regular_sections, bottom_flux, top_flux, bottom_ending_zero, top_starting_zero.
- LevelNetwork : levelSet, Level, bottomLevel, topLevel, lowerLevel, upperLevel, levelPotential, levelNetwork ; level_bounds, levelNetwork_current/no_loop/divergence/kirchhoff/top/bottom. Une arête par carré orientée du haut vers le bas ; sommets = niveaux distincts, pas segments maximaux.
- LevelEnergy : levelNetwork_energy_eq_sum_area, levelNetwork_energy_eq_height_mul_width, area_eq_sum_via_energy (seconde preuve T01, via sections).
- LevelDirichlet : levelNetwork_exists_tail/directed_to_bottom/reaches_bottom/dirichlet_unique, levelPotential_unique.
- Transpose : Square.transpose, Tiling.transpose, appartenance après échange des coordonnées, transpose_isPerfect_iff.
- Rational : normalized_levels_rational, normalized_vertical_rational, normalized_rational (T08 : W/H, x_i/H, y_i/H, side_i/H rationnels).
- Integer : exists_common_denominator, IsIntegral, exists_integral_scale, exists_integral_scale_preserving_perfection (T09).
- Divisibility : level_multiple_of_sides, dimensions_multiples_of_sides, isIntegral_iff_sides, scale_integral_of_side_multiples (multiples communs des côtés -> coordonnées et dimensions).
- Primitive : IsPrimitive (côtés naturels de PGCD 1), exists_nat_sides, IsPrimitive.isIntegral, exists_primitive_scale, primitive_scale_unique, existsUnique_primitive_scale, exists_primitive_scale_preserving_perfection. Unicité du rapport pour pavage indexé fixé.
##### Reseaux
- Basic : Network V E (tail,head), current (différence des potentiels), divergence (flux sortant moins entrant), current_add_const.
- Energy : energy, sum_mul_divergence (identité bilinéaire), energy_eq_sum_mul_divergence, energy_nonneg, energy_eq_zero_iff.
- Dirichlet : Step, Adj, Reaches (Relation.ReflTransGen), current_sub, divergence_sub, potential_eq_of_reaches, dirichlet_unique, exists_tail_of_flux.
- Incidence : incidence (différence de deux indicatrices), incidence_loop/map/column_sum, transpose_incidence_mulVec, incidence_mulVec, transpose_incidence_current, incidence_current_divergence.
- Laplacian : laplacian = BBᵀ, laplacian_transpose, laplacian_mulVec_const/divergence, laplacian_quadratic_eq_energy/nonneg.
- ReducedLaplacian : zeroExtend, zeroExtend_boundary/interior, reducedLaplacian, reducedLaplacian_mulVec/transpose/injective/isUnit/det_ne_zero (frontière Finset, chaque sommet atteint la frontière).
- Rational : laplacian_map, reducedLaplacian_map, matrix_mulVec_injective_of_map, matrix_mulVec_surjective_of_map, reducedLaplacian_rat_isUnit, exists_rat_dirichlet, rat_of_real_dirichlet.
- Divisibility : potential_multiple_of_directed_path (pas de finitude ni Kirchhoff requis).

### Extrait L58–76

#### Certification (021, validée : 25 modules, 147 déclarations auditées)
- Pavages/Certificate.lean : carrier_isClosed, closure_open_rectangle, volume_square_union, rectangle_eq_iUnion_of_area, disjoint_of_separated, Tiling.ofCertificate, NatSquare.toSquare, Tiling.ofNatCertificate. Recouvrement par égalité des aires + inclusion + disjonction intérieure + fermeture. Certificats naturels : calculs finis, pas de native_decide.
- Pavages/Example32x33.lean : example32x33Data, example32x33, example32x33_isPerfect/isPrimitive, exists_perfect_rectangle_order_nine. Coordonnées (x,y,side) : (0,0,18),(18,0,14),(18,14,4),(22,14,10),(0,18,15),(15,18,7),(22,24,1),(23,24,9),(15,25,8).
- Compilation et audit réussis ; T11 (existence d’un rectangle parfait non trivial) validé. 25 modules, 147 déclarations auditées attendues.

#### Exemples (022, validé)
- Pavages/Example112x112.lean : example112x112Data, example112x112, example112x112_isPerfect/isPrimitive, exists_perfect_square_order_twenty_one, exists_nontrivial_perfect_square. Duijvestijn (1978), https://oeis.org/A014530 ; https://squaring.net/sq/ss/spss/o21/spsso21.html
- Pavages/Existence.lean : exists_nontrivial_perfect_nonsquare_rectangle. T11/T12 acquis ; simplicité et minimalité non démontrées.

#### Transformations (023, validé : 29 modules, 184 déclarations)
- Reindex : Tiling.reindex (Fin m ≃ Fin n), invariances perfection/intégralité/primitivité, gcd_univ_reindex.
- Symmetry : Square.reflectX, Tiling.reflectX/reflectY/rotate90/rotate180/rotate270/antiTranspose, invariances perfection/primitivité, rotate90_coords.

#### Commande 024 : équivalence et simplicité
- Pavages/Equivalence.lean : PackedTiling (width,height,order,tiling), Equivalent engendrée par scale/reindex/reflectX/transpose et clôture réflexive, symétrique, transitive ; autres symétries dérivées ; invariants ordre, perfection, carré ; tilingSetoid, TilingClass (quotient), of, order, IsPerfect, IsSquare, exists_primitive. Pas encore de canonisation ni de critère calculable d'équivalence.
- Pavages/Simple.lean : translatedRectangle, IsComposite (sous-famille propre d'au moins deux carrés dont la réunion est un rectangle), IsSimple, order_ge_three_of_composite, isSimple_of_order_le_two. Simplicité des exemples à certifier.
- Compilation et audit réussis ; 31 modules, 219 déclarations auditées.
- Dernier journal : ~/Theorie/temp/theorie-024.log.

### Extrait L220–283

#### 035 — Composantes de segments horizontaux
Essai isolé 034 accepté sous Lean 4.33.1. Intégration dans Topologie/HorizontalSegments.lean, namespace Theorie.Topologie, import de Topologie.IntersectionGraph. Vérification du projet avec Verifier.sh --audit puis contrôle des deux déclarations depuis le module importé (temp/theorie-035.log).
- horizontal_of_finite_heights : C ⊆ ℝ × ℝ connexe non vide, compact et de projection verticale finie est [a,b] × {h}, avec a ≤ b.
- horizontal_component : pour une famille finie de segments [lᵢ,rᵢ] × {yᵢ}, lᵢ ≤ rᵢ, chaque componentUnion est un tel segment. Le lien à connectedComponentIn passe par 029. Si la famille est vide il n’y a aucune composante. Une intersection ponctuelle suffit.
La non-dégénérescence pour les côtés des carrés, la définition des sommets et la conservation locale restent à établir. La suggestion letI de 034 concerne IntersectionGraph, inchangé.


#### 037b — Application aux pavages (T03 partiel)
Essai 036 rejeté. La dérivation automatique de Fintype a échoué et quatre rapports ont mentionné sorryAx. 036b accepté avec instance explicite horizontalSideFintype. 037 a compilé le module, mais le contrôle global a cherché les neuf noms sans HorizontalSides. Le script a retiré le module. 037b qualifie les neuf directives #print axioms depuis Theorie.Pavages, selon la convention de Equivalence.lean. Intégration dans Pavages/HorizontalSides.lean, namespace Theorie.Pavages.HorizontalSides. Audit du projet puis contrôle des neuf déclarations par import (temp/theorie-037b.log).
- side_closed, side_connected, side_subset_tile : chaque côté fermé est connexe et inclus dans sa pièce.
- support_eq_component : pour tout point du support, celui-ci est sa composante relative dans la réunion des côtés horizontaux.
- support_segment : chaque support est [a,b] × {h}, avec a < b car il contient un côté complet de longueur positive. unique_height donne une unique hauteur pour chaque composante.
- boundary_subset et unique_boundary_component : pour h = 0 ou h = H, le bord [0,W] × {h} appartient à la réunion et forme précisément le support d’une unique composante. Le recouvrement et les bornes forcent les pièces rencontrées à toucher ce bord. La connexité du bord et la hauteur constante donnent les deux inclusions.
Aucune hypothèse de perfection, simplicité ou absence de croisement. Les deux pôles comme termes Lean, leur distinction explicite, le réseau abstrait, Kirchhoff local et le plongement restent à construire.


#### 038 — T03 et T04 partiels, réseau abstrait
Pavages/ComponentNetwork.lean dans Theorie.Pavages.HorizontalSides. Audit via Verifier.sh --audit puis contrôle des déclarations par import, voir temp/theorie-038.log.
- componentPotential_spec tire le potentiel de unique_height. support_bottomPole et support_topPole caractérisent les supports des deux pôles. Les potentiels 0 et H avec H > 0 impliquent topPole_ne_bottomPole.
- sideComponent associe chaque côté à sa composante. sideSet_subset_support et componentPotential_side identifient le potentiel à la hauteur du côté. Pour componentNetwork, courant unitaire = (y + s) − y = s > 0, donc aucune boucle.
- eq_of_same_endpoints : sous IsPerfect, mêmes extrémités ordonnées ⇒ mêmes courants ⇒ mêmes côtés ⇒ même indice. Voir la remarque de B02 §1.1. La réciproque sur la perfection n’est pas revendiquée.
Restent la conservation par segment, les flux aux pôles, la connexité, la projection vers les niveaux et, séparément, le plongement et la dualité.


#### 039 — Sections horizontales localisées, T04
Pavages/LocalSlices.lean, namespace Theorie.Pavages. Square.widthIn J mesure en réel l’intersection de la projection horizontale fermée d’une pièce avec J. widthIn_of_subset et widthIn_of_disjoint donnent le côté entier et zéro respectivement. J mesurable inclus dans [0,W] assure la finitude des mesures utilisées.
- Tiling.horizontal_sum_in : à hauteur régulière dans [0,H], la somme des longueurs restreintes actives vaut la mesure de J. Les intervalles ouverts et fermés restreints coïncident presque partout. Tiling.horizontal_sum_Icc donne q−p pour J = [p,q], même si p = q.
- Tiling.level_balance_in : à toute hauteur strictement intérieure, les deux sommes restreintes sur les bords supérieurs et inférieurs sont égales. Preuve par les voisins réguliers de CriticalLevels et compensation des traversants.
- Pour chaque composante intérieure C = J × {h}, relier les deux sommes aux arêtes de componentNetwork via les incidences et la disjonction des supports. Cela suffit pour la divergence nulle. L’égalité de chaque somme à la longueur du segment demande en plus d’écarter la contribution des traversants. Aucun de ces passages aux composantes n’est revendiqué ici.


#### 040 — Loi des nœuds par composante horizontale (T04)
Pavages/ComponentKirchhoff.lean, namespace Theorie.Pavages.HorizontalSides. B02 §1.2 (1.21) et (1.23). Preuve par localisation de 039.
- support_subset_rectangle et interior_height. Un point du support appartient à une pièce. Si sa hauteur vaut 0 ou H, ce point appartient au support du pôle correspondant. La disjonction des supports exclut alors tout autre sommet.
- side_contribution. Quand le support est J × {h}, la contribution du côté j à la composante est son côté multiplié par l’indicatrice d’appartenance. Elle est égale à la longueur restreinte à J multipliée par l’indicatrice de hauteur h. L’inclusion ou la disjonction des projections s’utilise seulement pour des côtés de même hauteur.
- componentNetwork_divergence et componentNetwork_kirchhoff. Les deux sommes localisées sont le courant sortant (bords supérieurs) et entrant (bords inférieurs). La divergence est nulle à chaque sommet distinct des deux pôles par level_balance_in, même si plusieurs composantes ont même hauteur. Aucune hypothèse de perfection.
- widthIn_full, componentNetwork_top et componentNetwork_bottom. Aux deux pôles, les projections sont dans [0,W]. Les flux de CriticalLevels donnent les divergences +W au sommet supérieur et −W au sommet inférieur.
Le fait que chaque somme intérieure soit la longueur du segment reste à établir. La connexité, la projection vers les niveaux et la planarité du réseau n’en sont pas des hypothèses et ne sont pas prouvées ici.


#### 041 — Interprétation métrique de B02 (1.21)
Pavages/ComponentFlux.lean dans Theorie.Pavages.HorizontalSides. Hypothèses de Tiling uniquement, sans perfection.
- side_disjoint_interior et support_disjoint_interior. Les côtés horizontaux évitent l’intérieur ouvert de toute pièce. Pour deux indices différents, appliquer tiles_separated. Pour le même indice, utiliser la hauteur du bord.
- crossing_width_zero. Si le support est J × {h}, une pièce verticalement active à h a une projection ouverte disjointe de J. Sa projection fermée peut rencontrer J aux extrémités. Ioo_ae_eq_Icc, ae_eq_set_inter et measureReal_congr permettent de conclure que widthIn J = 0.
- outgoing_eq_length. Pour tout sommet hors pôles de support [a,b] × {h}, la somme des courants des arêtes dont il est la source vaut b−a. Sur la section régulière immédiatement inférieure fournie par exists_regular_neighbors, les traversants contribuent zéro. Le terme de chaque autre pièce est identifié par side_contribution. La somme vaut b−a par horizontal_sum_Icc.
- incoming_eq_length. La somme des courants des arêtes dont il est la cible vaut aussi b−a par componentNetwork_kirchhoff (040). Cette preuve dépend de la loi des nœuds déjà établie par compensation des traversants. Elle ne sert pas de prémisse à 040.
Les deux pôles relèvent des flux extérieurs de 040. Connexité, projection et plongement sont des objectifs distincts.


#### 042 — Accessibilité des pôles et connexité
Dans le cadre de B02 §§1.1–1.2, déduction à partir des flux de 040–041 et de la positivité de 038. Preuve propre au projet, inspirée de la descente de LevelDirichlet. On conserve les relations de Reseaux/Dirichlet. Step suit une arête, ReflTransGen Step autorise aussi le chemin vide, Reaches oublie le sens.
- Reseaux/DirectedPaths.lean, namespace Theorie.Reseaux.Network. directed_to_sink suppose les sommets en nombre fini, tous les courants strictement positifs et une arête sortante en tout sommet sauf éventuellement s. Depuis v, le potentiel atteint un minimum parmi les sommets accessibles. Une arête sortante y contredirait la minimalité, donc ce sommet est s. directed_from_source utilise le maximum parmi les sommets pouvant atteindre v et une arête entrante hors de la source. Ni finitude des arêtes ni Kirchhoff requis. reaches_of_common_sink joint deux chemins en oubliant le sens du second et en le parcourant à rebours.
- Pavages/ComponentPaths.lean, namespace Theorie.Pavages.HorizontalSides. finite_components résulte de la surjectivité de sideComponent. componentNetwork_exists_tail et componentNetwork_exists_head utilisent b−a > 0 hors des pôles, +W en haut et −W en bas. componentNetwork_directed_from_top et componentNetwork_directed_to_bottom donnent les deux accessibilités pour toute composante. componentNetwork_connected établit Reaches entre toute paire, sans perfection.
Ces résultats ne prouvent ni forte connexité orientée ni plongement planaire. Deux composantes distinctes peuvent être traitées sans supposer leurs potentiels distincts.


#### 043b — T03–T04, lien entre les réseaux
Mise en œuvre de la preuve proposée en 032. Déduction du projet dans le cadre de B02 §§1.1–1.2. La projection vers LevelNetwork est propre à notre comparaison.
- Reseaux/Projection.lean, namespace Theorie.Reseaux.Network. G et K ont le même type d’arêtes. Pour une application p des sommets envoyant tail sur tail et head sur head, current_pullback identifie les courants de u ∘ p sur G et de u sur K. energy_pullback donne l’égalité des énergies si les arêtes sont en nombre fini. Pas de surjectivité requise.
- Pour deux ensembles finis de sommets et des arêtes en nombre fini, sum_mul_divergence_pullback applique sum_mul_divergence à deux fonctions u et w sur K et à leurs composées avec p sur G. Les sommes sur les arêtes sont égales terme à terme. En choisissant pour w l’indicatrice de y, divergence_eq_sum_fiber donne la divergence en y comme somme des divergences sur les x tels que p x = y, y compris pour une fibre vide.
- Pavages/LevelProjection.lean, namespace Theorie.Pavages.HorizontalSides. componentPotential_mem_levelSet utilise le pôle bas ou une arête sortante de 042. levelProjection préserve les pôles et les extrémités (suffixes bottom, top, tail, head). levelProjection_surjective utilise le niveau bas ou levelNetwork_exists_tail. levelProjection_eq_iff caractérise les fibres. levelPotential_pullback est définitionnel. levelProjection_current, levelProjection_energy et levelProjection_divergence spécialisent les résultats généraux au potentiel géométrique. Pour la somme, une instance Fintype des composantes peut être obtenue via finite_components et Fintype.ofFinite.
Le premier essai 043 a échoué avant installation. En 043b, divergence_eq_sum_fiber prend [DecidableEq U] pour utiliser dans la somme la même décision d’égalité que le réseau cible. Cette instance est disponible classiquement pour tout U.
La nullité des divergences locales entraîne celle de leur somme. Une somme nulle ne suffit pas à justifier les annulations individuelles. La preuve locale de 040 reste indépendante. Aucune hypothèse de perfection.

## Accès aux détails historiques
Les énoncés détaillés, hypothèses, noms de lemmes, tentatives et correctifs sont conservés sans perte dans le registre original (archive locale : `Archives/Avant-transition-01/THEOREMES.md`). Les numéros de ligne suivants désignent ce fichier figé. Les intitulés « candidat » ou « à confirmer » sont des états passés, non l’état 119e.

- L171 : 031 — Lecture critique des fondations, 12 décembre 2026
- L180 : 032 — Lecture des sources, 12 décembre 2026
- L197 : 033 — Bilan de la lecture intégrale des copies, 12 décembre 2026
- L214 : 034 — Choix A approuvé, étude préparatoire de T03 et T04
- L220 : 035 — Composantes de segments horizontaux
- L227 : 037b — Application aux pavages (T03 partiel)
- L236 : 038 — T03 et T04 partiels, réseau abstrait
- L244 : 039 — Sections horizontales localisées, T04
- L251 : 040 — Loi des nœuds par composante horizontale (T04)
- L260 : 041 — Interprétation métrique de B02 (1.21)
- L269 : 042 — Accessibilité des pôles et connexité
- L276 : 043b — T03–T04, lien entre les réseaux
- L285 : 044 — Bilan critique de l’orientation A, 12 décembre 2026

Voir également lignes 30–117 (inventaire technique initial, certification, transformations, premières revues).

## IX.J.2 — intégration 187

Sommes pondérées sur les familles historiques ; non-négativité, positivité et support strictement positif. Identités électriques déterminantales, rapports pondérés de conductance et résistance, somme des poids des arbres contenant une arête non bouclée. Les hypothèses globales d’accès aux pôles et de connexité sont préservées. Compatibilité unitaire certifiée ; réseaux élémentaires, boucles, parallèles, composantes disjointes et poids nuls contrôlés dans leurs périmètres respectifs.

Voir [registre exhaustif](../ETUDES/ETUDE-187-INTEGRATION.md) et [bilan 187](../BILANS/BILAN-187.md). P3 approuvée.

## IX.J.3 — lot 189 certifié, P3 acquise

Neuf nouveaux modules de Fondations regroupent les constructions génériques : Cauchy-Binet mixte pondéré, mineurs ordonnés, signes complémentaires, transport des énumérations, colonnes augmentées, signes des complémentaires et coordonnées matricielles.

Le module `Graphes.DoubleRootedForests` introduit les forêts doublement enracinées, l’unicité des racines atteintes et leur correspondance canonique. Les transports historiques de réseaux sont réutilisés sans modification des acquis.

Les résultats génériques demeurent indépendants des hypothèses électriques. Les cinq redondances identifiées par P2 sont écartées conformément aux arbitrages humains.

Voir le [registre exhaustif 189](../ETUDES/ETUDE-189-INTEGRATION.md).

## Interfaces scientifiques de référence E7

Les constructions du projet s’articulent avec les structures et résultats de Mathlib, sans identification abusive des représentations.

- [SimpleSupport](../../Graphes/SimpleSupport.lean) : `Network.edgePair` utilise `Sym2` ; `Network.simpleSupport` construit un `SimpleGraph` sous hypothèse d’absence de boucles. `Network.simpleSupport_reachable` conserve l’accessibilité. `Network.supportEdge_surjective` établit la surjectivité de la projection des indices vers les arêtes du support simple ; `Network.supportEdgeEquiv` exige en outre l’injectivité des paires d’extrémités. Les indices d’arêtes parallèles restent distincts dans le réseau.
- [IncidenceSpaces](../../Graphes/IncidenceSpaces.lean) : `Network.connectivityGraph` élimine les adjacences réflexives ; `Network.connectivityGraph_reachable` conserve l’accessibilité. `Network.finrank_cutSpace_add_components` relie la dimension de l’espace des coupures au nombre de composantes connexes, dans le cadre linéaire de sa signature.
- [IncidenceUnimodular](../../Graphes/IncidenceUnimodular.lean) : `HasSignedUnitColumns.isTotallyUnimodular` et `Network.incidence_isTotallyUnimodular` établissent l’unimodularité totale au sens de `Matrix.IsTotallyUnimodular`, y compris pour les réseaux comportant des boucles ou des arêtes parallèles.
- [ForestPolynomials](../../Reseaux/ForestPolynomials.lean) : `Network.spanningTreePolynomial_eval₂` relie les polynômes multivariés de Mathlib aux sommes pondérées des arbres.

Ces interfaces scientifiques sont distinctes des interfaces géométriques propres aux pavages. Elles ne constituent ni une identification générale entre réseaux indexés et graphes simples, ni une identification revendiquée avec une structure de matroïde de Mathlib.

Voir les six autres familles de relations scientifiques dans [Algèbre matricielle et arithmétique](Algebre-Arithmetique.md), ainsi que le [registre scientifique](../../THEOREMES.md).

## IX.J.4 — Fondations du transfert de courant — lot 190

Intégration scientifique certifiée ; P3 acquise le 19 décembre 2026.

### Fondations algébriques et combinatoires

| Module | Déclarations | Apports |
|---|---:|---|
| `Fondations.PrincipalMinors` | 11 | Mineurs principaux, développement déterminantal, changement de coefficients, multiplication diagonale, homothétie, réindexation et conjugaison signée. |
| `Fondations.PrincipalMinorPolynomial` | 3 | Monômes indexés par des ensembles finis, développement polynomial et extraction des coefficients. |
| `Fondations.DeterminantPerturbations` | 2 | Perturbations déterminantales avec inverse à droite explicite, puis spécialisation polynomiale. |
| `Fondations.FinsetRestrictions` | 6 | Restrictions aux sous-types finis, transport des mineurs et sommes sur les parties. |
| `Fondations.MixedPrincipalMinors` | 8 | Mineurs complémentaires, signes, inclusion-exclusion et déterminants associés aux prescriptions mixtes. |

### Fondations graphiques

| Module | Déclarations | Apports |
|---|---:|---|
| `Graphes.ReducedIncidenceSpaces` | 3 | Relations entre incidences complète et réduite, transposition et espace des coupures. |
| `Graphes.GraphicTreePrescriptions` | 2 | Caractérisation de l’indépendance par extension à un arbre couvrant et appartenance des ponts aux arbres couvrants. |

Ces sept modules totalisent 35 déclarations auditées, dont une définition et 34 théorèmes. Les résultats génériques sont séparés des spécialisations électriques.

Les développements réutilisent notamment les fondations historiques relatives aux déterminants diagonaux et aux monômes d’ensembles finis, ainsi que `Matrix.det_one_add_mul_comm`, `Finset.subtype`, `Finset.mem_subtype`, `Finset.subtype_mono` et `Finset.subtype_map_of_mem` de Mathlib. Les résultats génériques de changement de coefficients remplacent les spécialisations redondantes correspondantes.

Le transport des mineurs par correspondance des coefficients et la conjugaison signée ne constituent pas une formalisation générale des isomorphismes de réseaux.

Voir le [registre exhaustif 190](../ETUDES/ETUDE-190-INTEGRATION.md).

## IX.K.2 — Lot 192 — Mission020

Décomposition conforme entière, support fini, norme quadratique, parité, minimum positif, orthogonalité et facteurs supportés. Fondations génériques certifiées dans IntegralConformalDecomposition, IntegralLatticeMetric et IntegralLatticeOrthogonality. Voir le [registre 192](../ETUDES/ETUDE-192-INTEGRATION.md). P3 acquise le 22 décembre 2026.
