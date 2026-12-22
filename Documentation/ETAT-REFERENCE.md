# Theorie — État de référence du 14 décembre 2026

Diagnostic de transition, établi sur l’archive reçue, intégré après approbation dans la documentation. Ne constitue ni une validation Lean nouvelle ni une décision scientifique. Dernier état rapporté : 119e ; transition documentaire 120.

## Périmètre et contrôles directs
- Archive SHA-256 : `eb8f0279570b4346bda638362fc5c0741d33f2e14d90a7f3909295b74fa46797` ; contrôle CRC réussi.
- 176 entrées, 173 fichiers, 3 répertoires ; 1 666 667 octets décompressés.
- 142 sources Lean, 20 366 lignes : Pavages 76, Reseaux 64, Topologie 2. 26 Markdown, 717 134 caractères Unicode. Configuration : `.gitignore`, `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`, `Verifier.sh`.
- Reproduction de la sélection des noms de Verifier.sh : 818 + 591 + 15 directives, plus 5 noms de Basic, soit 1 429 noms distincts. Ce n’est ni un inventaire exhaustif des déclarations ni une exécution de l’audit.
- Imports internes présents : 108 Pavages→Pavages, 78 Reseaux→Reseaux, 28 Pavages→Reseaux, 1 Pavages→Topologie, 1 Topologie→Topologie. Comptage des occurrences d’import direct, pas cartographie transitive. Aucun import interne absent.
- Recherche lexicale : pas de sorry/admit/axiom/native_decide manifeste dans le code ; ne remplace pas l’analyse de Lean. Les noms de modules apparaissent dans les LISTING correspondants ; contrôle de présence textuelle, pas validation exhaustive des descriptions.
- Empreintes individuelles des 173 fichiers dans le fichier compagnon (archive locale : `Archives/EMPREINTES-Theorie-2026-12-14.sha256`). Elles sont celles de l’archive, non du PC local.

## Validation rapportée et limites
REPRISE.md, BILAN-119.md et THEOREMES.md concordent : 119e, 142 modules, AUDIT=OK 1429 déclarations, axiomes usuels, 8850 jobs, build 18 s. Journal cité : temp/theorie-119e-audit.log, absent de l’archive initiale ; retrouvé localement (voir addendum). 112b : 114 modules, 936 déclarations. Depuis : 493 déclarations, cinq lots et douze correctifs. Ni Lean, ni Lake, ni dépendances/caches, ni journaux originaux accessibles dans l’archive/environnement d’examen. Aucune compilation ou vérification conceptuelle/mathématique exhaustive effectuée. Les lectures bibliographiques sont rapportées par les documents, non renouvelées ici.

## Carte scientifique indicative (déclarations présentes)
- Fondations/A : Pavages/Basic.lean (`Tiling`, `Tiling.IsPerfect`), Rational.lean (`Tiling.normalized_rational`), Primitive.lean, Equivalence.lean ; Topologie/IntersectionGraph.lean (`componentUnion_eq_connectedComponentIn`) ; LevelNetwork, ComponentNetwork, ComponentKirchhoff, LevelProjection. Carrés fermés axiaux positifs ; perfection = injectivité des côtés, n=1 admis ; B02 distingue la non-trivialité. Réseaux unitaires indexés, boucles/parallèles possibles, composantes géométriques distinctes des niveaux agrégés.
- I : Reseaux/ForestEnumeration.lean (`Network.reducedLaplacian_det_eq_card_rootedSpanningForests`, `Network.reducedLaplacian_singleton_det_eq_card_spanningTrees`), Dirichlet, Thomson, Schur, déterminants, TU, Cauchy-Binet ; Pavages/PrimitiveBounds et TilingFiniteness (`finite_tilingClassesOfOrder`). Bornes et finitude, pas de canonisation ; extensions pondérées, mineurs non principaux, réponse générale différés.
- II : Reseaux/NineEdges.lean (`Network.nine_le_card_of_one_lt` sous hypothèses de courant et harmonicité), Pavages/OrderSpectrum.lean (`least_nontrivial_perfect_order`, `example32x33_isSimple`, `exists_perfect_iff_nine_le`, `exists_perfect_composite_iff_ten_le`). Dimensions libres, minimum non trivial 9, composé parfait minimum 10. Certificats 32×33 ordre 9 et 112×112 ordre 21 ; simplicité et minimalité de ce dernier non acquises.
- III/III.6 : VertexSeparators, IncidentRegion, PolarCompletion, RectangleSeparations (`composite_iff_exists_partial_edgeSeparation`), SimplicityCriteria (`simple_iff_no_full_height_and_all_partial_three_connected` sous perfection et 1<n ; toutes résolutions admissibles). Sans croisement, résolution vide suffit. Contre-exemple particulier ETUDE-114 : argument papier rapporté, certification différée.
- IV : IncidenceSpaces, IncidenceDuality (`Network.IsIncidenceDual` : orthogonalité entière, connexité des deux réseaux, relation de cardinalité), TreeDuality. Pas de plongement implicite.
- V : scission horizontale complète, SplitIncidence (`split_incidence_product`, `split_incidence_boundary`), SplitDuality (`completed_geometric_duality`), SplitApplications (`split_conductance_eq`, `split_resistance_eq`, `split_dual_tree_counts`). Complétion polaire et dualité d’incidence ; pas de reconstruction.
- P : PlaneDrawings, TrackContraction, ExteriorPolarArc, PolarPlaneDrawings (`partialCompletedNetwork_isPlaneDrawable`), MapDarts/RotationMaps/MapConnectivity/MapIncidence/MapDuality (`RotationMap.realizes_dual_iff`, avec labels exacts). Arcs sans boucle, cartes combinatoires avec boucles/parallèles ; pas de correspondance dessin-carte prouvée, pas de classification de surfaces ni critères généraux Whitney/Mac Lane.

## Décisions et prochaine action scientifique
Mission originale dans METHODOLOGIE.md, à conserver verbatim. 026 : 025 suspendue ; après 029 : reprise critique ; 087 : 3.3 approuvée ; 088 : III.6 suspendue, suspension levée par 115 ; 089 : grouper les étapes ; 093b : IV.1–IV.3 approuvées ; 115 : reprise III.6 et planéité ; 116 : lots 150–200 si pertinent, sans quota, compilation séquentielle, corrections groupées et audit global ; 14 décembre : évaluation de la clôture de P ; 120 : périmètre utile P achevé, extensions différées et nouvelle conversation recommandée. VI est une proposition, pas une autorisation scientifique ; T14, 3.5, 025 restent non engagées/non approuvées selon leur statut. Réexaminer VI avec B02 §4, B08 §6 et B24 §6.1 ; vérifier la construction et ses hypothèses, sans présumer bijection ni récupération des réseaux. Ne lancer aucune formalisation dans cette transition.

## Environnement
Lean `leanprover/lean4:v4.33.1` ; Mathlib `0df444a360eaa60ab8c11dca51a86af692955474` ; 8 dépendances héritées verrouillées par lake-manifest.json. Lake globs `Pavages.+`, `Reseaux.+`, `Topologie.+`. Selon METHODOLOGIE : WSL/Ubuntu, ~/Theorie, packages partagés vers ~/Mathlib/formal-conjectures/.lake/packages, cache local persistant .lake/build, WSL 7,6 Gio et ENOMEM 115 rapportés dans REPRISE ; LEAN_NUM_THREADS=1 pour séquencer. Aucun lake update, nettoyage partagé ou changement de versions. Verifier.sh vérifie les révisions HEAD et présence du cache Mathlib ; build incrémental, --audit, --check, --full, --clean ; politique propext, Classical.choice, Quot.sound. Révisions présentes dans manifeste, état effectif du PC non vérifié. Scripts numérotés transmis via Downloads ; retour log avec iconv UTF-8 vers UTF-16LE et clip.exe.

## Diagnostic documentaire de l’archive initiale
- REPRISE.md : 9 795 caractères Unicode, 10 201 octets UTF-8 ; conforme au plafond en caractères mais marge 205 seulement. Clarifier mesure des scripts historiques ; viser 6 000–8 000 caractères.
- THEOREMES.md : 448 407 caractères, 2 239 lignes, 26 titres de reprises intégrées ; table initiale datée 024 avec T03/T04/T07/T11/T13 devenus partiellement ou totalement obsolètes. Les états candidats et confirmés coexistent. Ce sont essentiellement des états historiques insuffisamment séparés, non preuve d’une contradiction mathématique.
- DEFINITIONS.md : 45 809 caractères, table initiale « réseau polaire normal absent », compléments ultérieurs ; synthèse conceptuelle actuelle à isoler. BIBLIOGRAPHIE.md : 44 647 caractères, B01–B24 plus références ultérieures dispersées ; préserver profondeur des lectures, liens et conventions.
- LISTING racine 14 618 caractères ; Pavages 13 325 ; Reseaux 12 624 ; Topologie 338. Présence des noms vérifiée, mais accumulation chronologique (y compris mentions de candidats désormais validés). temp/LISTING.md attendu localement, non transmis.
- METHODOLOGIE.md 14 844 caractères : mission originale, règles, événements et directives successives mêlés. Ne pas attribuer une recommandation IA à l’utilisateur ; les accords sont rapportés par les documents, sauf instructions directes de la présente mission.
- Verifier.sh audite la sélection explicite, pas toutes les déclarations ; couverture à étudier en étape 5. Contrôle HEAD ne prouve pas l’absence de modifications non commitées dans les dépendances. Ne pas modifier le vérificateur aujourd’hui.

## Proposition initiale (historique, désormais approuvée)
Proposition soumise dans la conversation avant réalisation : conserver les sources et outils à l’identique, distinguer documents courants et archives exactes, raccourcir les reprises et listings, préserver tous les identifiants, lectures et historiques. À ce stade historique, aucun fichier du projet n’avait été modifié. Les contrôles locaux prévus ont ensuite réussi (voir addendum).


## Addendum transition 121
Le diagnostic ci-dessus décrit l’archive initiale, pas les volumes des documents réorganisés. La proposition a été approuvée le 14 décembre 2026 ; état Lean inchangé. Voir [bilan de transition](BILANS/BILAN-121.md) pour la réalisation et ses limites.

### Confirmation locale du 14 décembre 2026
Le retour du script 121 communiqué par l’utilisateur confirme le précontrôle des 173 fichiers, l’identité des 142 sources Lean et des 5 fichiers techniques, les 26 Markdown archivés, les 69 fichiers documentaires, 17 anciens chemins retirés, 367 liens et les listings des bibliothèques. temp/LISTING.md présent. Le journal 119e est présent, SHA-256 `49d4323dfadee7b10ce609dabbef504a2cf0ea08a96619abe46ee3d103eeab4e` ; les lignes extraites indiquent 8850 jobs, LAKE_BUILD=OK (18s), AUDIT=OK (1429 déclarations, axiomes usuels). Le journal intégral n’a pas été transmis ; aucune nouvelle compilation ni inspection des caches ou des dépendances installées. L’état de référence initial est conservé comme photographie historique ; état documentaire courant 121. Voir [BILAN-121](BILANS/BILAN-121.md).

## Addendum scientifique — état formel 122b
Le diagnostic de référence et ses empreintes historiques restent intacts. Après accord direct de l’utilisateur sur VI, le retour 122b confirme 5 nouveaux modules, les 142 sources antérieures et 5 fichiers techniques inchangés, cinq compilations ciblées réussies, 8855 jobs, LAKE_BUILD=OK (19s), AUDIT=OK (1470 déclarations, axiomes usuels uniquement). Dernier état formel rapporté : 122b, 147 modules (78 Pavages, 67 Reseaux, 2 Topologie). Voir [ETUDE-122](ETUDES/ETUDE-122.md) pour les trois validations et les limites. Aucun nouvel audit par l’assistant, aucune transition méthodologique ultérieure.

## Addendum scientifique — état formel 124a, confirmation 125
Retour utilisateur : précontrôle et installation 124a réussis ; 147 sources antérieures et 5 fichiers techniques inchangés ; cinq builds ciblés réussis, 8860 jobs, LAKE_BUILD=OK (6s), AUDIT=OK (1506 déclarations, axiomes usuels uniquement), LOT_124a=COMPILATION_ET_AUDIT_OK. Dernier état formel rapporté : 124a, 152 modules (81 Pavages, 69 Reseaux, 2 Topologie). Voir [ETUDE-124](ETUDES/ETUDE-124.md) pour les validations et les limites ; 16 avertissements distincts propres au projet, à traiter selon l’accord 125 dans [DECISIONS](DECISIONS.md). Aucun nouvel audit par l’assistant ni changement de l’environnement technique. Journal local temp/theorie-124a.log ; empreinte contrôlée et affichée par le script documentaire 125.

## Addendum scientifique — état formel 126a, confirmation 127
Retour utilisateur : précontrôle et installation réussis ; 152 sources antérieures et cinq fichiers techniques inchangés ; quatre builds ciblés, 8864 jobs, LAKE_BUILD=OK (18s), AUDIT=OK (1545 déclarations, axiomes usuels), LOT_126a=COMPILATION_ET_AUDIT_OK. 156 modules (83 Pavages, 71 Reseaux, 2 Topologie). Journal local temp/theorie-126a.log ; empreinte affichée lors de l'installation 127. 27 messages d'avertissement distincts sur 25 emplacements. 127 est une candidature de nettoyage, pas encore une nouvelle validation. Voir [BILAN-127](BILANS/BILAN-127.md).

## Addendum scientifique — état formel 127a, confirmation 127b
Retour utilisateur : builds ciblés et global réussis, 8864 jobs, LAKE_BUILD=OK (18s), AUDIT=OK (1545 déclarations, axiomes usuels), AVERTISSEMENTS_PROJET=1 ; LOT_127a=COMPILATION_ET_AUDIT_OK_AVERTISSEMENTS_RESIDUELS. 156 modules, 12 sources VI nettoyées, inventaire et environnement inchangés. Dernier état formel rapporté : 127a. Journal local temp/theorie-127a.log ; 127b est une correction résiduelle candidate, la clôture de VI reste différée.

## Addendum scientifique — état formel 127b, confirmation 129
Retour utilisateur : builds ciblés réussis, LAKE_BUILD=OK (19s), 8864 jobs, AUDIT=OK : 1545 declarations, axiomes usuels uniquement, AVERTISSEMENTS_PROJET=0. LOT_127b=COMPILATION_ET_AUDIT_OK_SANS_AVERTISSEMENT_PROJET ; attendre confirmation du retour. 156 modules (83 Pavages, 71 Reseaux, 2 Topologie). VI clôturée dans son périmètre utile. Journal local temp/theorie-127b.log, contrôlé et empreinte affichée par la livraison 129. Les 142 anciennes sources pré-VI et les cinq fichiers techniques sont inchangés. VII approuvée après ETUDE-128-T14 ; 129 est candidat, +8 Pavages et +103 déclarations sélectionnées ; aucun nouveau résultat déclaré formellement acquis avant audit réussi.

## Addendum scientifique — état formel 129c, confirmation 130
Retour utilisateur : précontrôle et installation réussis, huit modules ciblés compilés, 8872 jobs, LAKE_BUILD=OK (18s), AUDIT=OK : 1648 declarations, axiomes usuels uniquement., AVERTISSEMENTS_PROJET=8 ; suivre selon accord 125 ; LOT_129c=COMPILATION_ET_AUDIT_OK. 164 modules (91 Pavages, 71 Reseaux, 2 Topologie). VI reste clôturée ; VII.1 et arithmétique préparatoire VII.2 validées formellement. Le journal local temp/theorie-129c.log est contrôlé et identifié par le script 130. Les huit avertissements seront traités selon 125. 130 candidat : +5 Pavages, +95 noms destinés à l’audit ; famille géométrique de rectangles larges et certificat rotor-stator, voir ETUDE-130. Aucun nouveau résultat formel acquis avant succès de l’audit. Aucune modification du vérificateur ni de l’environnement.

## Addendum scientifique — état formel 130a, confirmation 131
Retour utilisateur : précontrôle et installation réussis, cinq modules compilés, 8877 jobs, LAKE_BUILD=OK (18s), AUDIT=OK : 1743 declarations, axiomes usuels uniquement., AVERTISSEMENTS_PROJET=15 ; suivre selon accord 125 ; LOT_130a=COMPILATION_ET_AUDIT_OK. 169 modules (96 Pavages, 71 Reseaux, 2 Topologie). VII.2 et certificat rotor-stator acquis. Depuis 127b : +13 modules, +198 noms. 131 candidat : +5 Pavages, +45 noms, assemblage parfait du rotor-stator, évitement unitaire et T14 sous ses trois formes. Aucun nouveau résultat formel acquis avant audit réussi. Le journal temp/theorie-130a.log est contrôlé et identifié par la livraison 131. Linters, cinq fichiers techniques et 169 sources préservés.

## Addendum scientifique — état formel 131b, confirmation 132
Retour utilisateur : cinq builds ciblés réussis, 8882 jobs, LAKE_BUILD=OK (18s), AUDIT=OK : 1788 declarations, axiomes usuels uniquement., AVERTISSEMENTS_PROJET=21 ; suivre selon accord 125 ; LOT_131b=COMPILATION_ET_AUDIT_OK. 174 modules (101 Pavages, 71 Reseaux, 2 Topologie). T14 et évitement inconditionnel acquis. Depuis 127b : +18 modules, +243 noms. Nettoyage 132 candidat ; pas de clôture avant audit sans avertissement. Journal local temp/theorie-131b.log, contrôlé et identifié par le script 132. Voir BILAN-132.

## Confirmation 132 et diagnostic 133
Retour 132 confirmé, VII clôturée. 174 modules, 1788 noms audités, aucun avertissement projet, build global 169 s avec cinq reconstructions, 8882 jobs. SHA-256 de temp/theorie-132.log df854345981b45da27dab890f3cc4ef0af0629b7150bc0b9af7090dd0030fec5. Diagnostic 133, groupe Lean 55299b9764177196b349ae092306bb9ec21088053dc0a102a683ce7b3849ae91 et technique 402175f003664305f292e78bbf8ca4814b9ebf49b274220bedaaba469cd8f96d identiques au ZIP (lignes sha256sum triées par chemin). Ce rapprochement a posteriori ne lie pas cryptographiquement le build à ces sources. WSL2 7,6 Gio, swap 2 Gio, Lean 4.33.1, Lake 5.0.0-src+819816b, neuf HEAD conformes et statuts propres. .lake/packages lui-même n’est pas un lien. Respecter les paquets potentiellement partagés. 174 olean présents. Lean.isInternalDetail absent. Lot 134 candidat distinct des acquis formels.

## État formel 134b confirmé
174 modules, 2930 noms distincts contrôlés, 1788 comparés, aucun écart ni avertissement projet. Premier recentrage validé, groupe Lean b90b0878c878e11a427fc57a1ab3d7914717a3666d50e6305a376c8dd451a541. Voir [bilan intermédiaire](BILANS/BILAN-134b.md).

## Deuxième transition · 137 et 138
137 confirmé par le retour WSL, groupe Lean f967940624d51cdec62576378311ba23bfe23339c6731606d6af2788e3166b2a. 174 modules, 2 930 noms, audit historique de 1 788 noms, zéro anomalie, conversion contrôlée dans les deux sens depuis 134b. Voir [bilan 138](BILANS/BILAN-138.md).

**138 validé localement.** 174 modules, 332 relations directes, zéro import global de Mathlib. Les quatre imports RingTheory ont été remplacés par un import explicite de la tactique dans le module utilisateur. Les 46 cibles ont compilé. Aucun avertissement projet, aucune divergence d’axiomes. Le contrôle des conversions dans les deux sens porte sur les états 137 et 138. Inspection en 10.65 s, RSS 3760664 Kio, 5320 modules chargés. Verifier.sh --audit en 5.45 s, build inclus.

Groupe Lean SHA-256 `90c441bbb794c880e2d9283527e8f2da5441a528f3e8d1ca7d9661c7bbd7f584`. Rapport `temp/controle134-kbhas1pw/rapport.json`. Sauvegarde `temp/installation138-exj_ifaq`.

## Confirmation de reprise 139 et candidature 140
Diagnostic en lecture seule : rapport 138 et pièces intègres, groupe Lean identique, groupes technique et outils identiques, écart documentaire seul (installation postérieure à la validation). 174 modules, 2930 constantes distinctes, 2945 occurrences, sélection historique 1788 ; aucune divergence d'audit, huit origines multiples avec types et corps concordants. Lean 4.33.1 et neuf packages conformes aux HEAD enregistrés. Aucun build nouveau. VIII approuvée directement. 140 candidat : deux modules Reseaux et 55 noms sélectionnés supplémentaires ; dernier état formel validé 138 tant que le retour de compilation/audit n'est pas examiné.

## État formel 140c — premier lot VIII.1 validé
Retour terminal utilisateur : LOT_140C=COMPILATION_ET_CONTROLE_CONSOLIDE_OK ; rapport promu `temp/controle134-4qirpwu8`, 176 modules (101 Pavages, 73 Reseaux, 2 Topologie), 339 imports directs, 13 relations structurellement redondantes, 3012 constantes distinctes, 3027 occurrences, sélection historique 1843, aucun avertissement/anomalie/divergence. Huit origines multiples, aucun corps différent signalé. Sources SHA-256 `47860d76c92dd4ad3836c5b4965da2adeb520c0fafbe8cb38cb73c303901e71b`. Technique et outils inchangés. Voir [ETUDE-140](ETUDES/ETUDE-140.md). 141 candidat : 7 modules, 145 nouveaux noms sélectionnés, 183 modules et 1988 noms au total ; aucune validation formelle anticipée.

## État formel 141d — VIII.2 validé
Retour terminal utilisateur 141d : compilation des sept modules et build global (3025 jobs) réussis ; tests témoins OK, audit historique 1988, inspection 3242 constantes distinctes et 3257 occurrences, huit origines multiples, aucun corps différent signalé, zéro avertissement, anomalie ou divergence. 183 modules (107 Pavages, 74 Reseaux, 2 Topologie), 357 imports, 16 redondances structurelles. Rapport promu `temp/controle134-g9euettx`. Sources SHA-256 `32bc65b191325fcdfd1573f7c0b59e3a1b494979dc07c87ba1486b547bcca1db`. Les résultats de VIII.2 sont désormais formellement validés dans leur périmètre : réseaux de niveaux, pas de composantes ; pas de normalisation ni classification. `IntegerCertificates` et `LevelPresentation` sont réutilisables. Les quatre correctifs ont été nécessaires pour conversions, imports, décisions finies et indices, sans changement des énoncés ; poursuivre 116 et 125.
142 candidat : 11 nouveaux modules Pavages et 166 noms historiques supplémentaires ; 194 modules et 2154 noms au total. Le dernier état formel validé reste 141d.

## État formel 142b — VIII.3 validé
142b validé : dernier module de bandes compilé, build global (3041 jobs) réussi, 2154 noms historiques, 3473 constantes distinctes et 3488 occurrences, 194 modules (118 Pavages, 74 Reseaux, 2 Topologie), 384 imports, 20 redondances structurelles, zéro avertissement, anomalie ou divergence ; huit origines multiples, aucun corps différent signalé. Rapport promu `temp/controle134-oa32seji`. Sources SHA-256 `fcffe5a369b83bd9dfdbe5cde613804e61f89f6b09f72de6b5227dfc34684689`. Technique et outils inchangés. Le critère de simplicité est exact, la version naturelle et les bandes témoins validées ; simplicité du 112×112 et des deux reconstructions acquise, sans minimalité ni unicité. Les réseaux de niveaux du 112×112, les quatre mineurs 37632, les arbres des complétions 75264, les grandeurs électriques et la reconstruction indexée sont validés. `eval_det` vérifié dans la version verrouillée. Pas de correspondance générale entre réseaux de niveaux et de composantes.
143 candidat : 8 modules et 167 noms sélectionnés supplémentaires ; dernier état global validé 142b.

## État formel 143a — VIII.4 validé
143a validé : 202 modules (123 Pavages, 77 Reseaux, 2 Topologie), 2321 noms historiques, 3673 constantes distinctes, 3688 occurrences, 401 imports, 20 redondances structurelles, zéro avertissement, anomalie ou divergence ; huit origines multiples, aucun corps différent signalé. Rapport promu `temp/controle134-t5twyryh`, build global 3049 jobs. Sources SHA-256 `5ad0095bbef42be1f23a3c0ab407945f60e73a0692da7838760f2231f4ee211a`. Technique et outils inchangés. VIII.4 validée dans son périmètre, pas de réalisation topologique ou normalisation générale.
144 candidat : 11 nouveaux modules Pavages et 200 noms sélectionnés supplémentaires ; dernier état global validé 143a.

## État formel 144a — VIII.5 validé
144a : build global 3060 jobs, 213 modules (134 Pavages, 77 Reseaux, 2 Topologie), 436 imports, 25 redondances, 2521 noms historiques, 3972 constantes distinctes, 3992 occurrences ; tests témoins OK, zéro avertissement, anomalie ou divergence. Rapport temp/controle134-34v7fns7, sources SHA-256 58744e7d21329c19d92bd84e5380be32e0cce5748d82cd3a5fe51854de697094. 13 origines multiples, une différence de corps signalée (widePair.eq_def ; types identiques), audit conforme. Voir [bilan 145](BILANS/BILAN-145.md). Lot 145 documentaire seulement : le rapport de référence demeure 144a.

## IX.E.1 — 146 candidat
145 documentaire installé et contrôlé (seul écart documentaire attendu par rapport au rapport 144a). 146 : 3 nouveaux modules, 33 nouveaux noms ; 216 modules et 2554 noms candidats. Rapport 144a reste la référence avant contrôle.

## IX.E.2 — 147 candidat
146 : trois cibles compilées, audit sain, rapport non promu pour quatre avertissements de section. 147 : 3 modules et 31 noms nouveaux ; 219 modules, 2585 noms, deux branches indépendantes après les interfaces. Le dernier rapport promu reste 144a.

## État formel 147b — IX.E.1–2 validés
147b : compilation ciblée et globale (3066 jobs), audit des 2585 noms, aucun avertissement, anomalie ou divergence ; 219 modules, 4050 constantes distinctes, 4071 occurrences, 451 imports, 25 redondances, 14 origines multiples et une différence de corps signalée (nombre inchangé). Rapport temp/controle134-j_p377d3, sources ff1b16dc4658ff3cf86392f054666a098364de1768c1a7731813e3e07f61810b.

## IX.E.3 — 148 candidat
6 nouveaux modules et 24 noms historiques ; 225 modules, 2609 noms. Référence 147b jusqu’au prochain contrôle promu.

## État formel 148b — IX.E.3 validé
148b : compilation ciblée et globale (3082 jobs), audit des 2609 noms, aucun avertissement, anomalie ou divergence ; 225 modules, 4075 constantes distinctes, 4096 occurrences, 466 imports, 25 redondances, 14 origines multiples et une différence de corps signalée (nombre inchangé). Rapport temp/controle134-4o_976nj, sources 08b1514e9461dd769f25db650a22f1f07026f91e6f321f080be6dafbd49f1879.

## IX.E.4 — 149 candidat
5 nouveaux modules, 29 noms historiques ; 230 modules, 2638 noms. Référence 148b jusqu’au prochain contrôle promu.

## État formel 149 — IX.E.4 validé
149 : compilation ciblée et globale (3087 jobs), audit des 2638 noms, aucun avertissement, anomalie ou divergence ; 230 modules, 4105 constantes distinctes, 4128 occurrences, 480 imports, 25 redondances, 15 origines multiples et une différence de corps signalée (nombre inchangé). Rapport temp/controle134-t03iquk6, sources a416062a214f3dfc959ecec8605683581717acf2bd1d722977c16117ca991c0e.

## IX.E.5 — 150 candidat
10 nouveaux modules, 33 noms historiques ; 240 modules, 2671 noms. Référence 149 jusqu’au prochain contrôle promu.

## État formel 150a — IX.E.5 validé
150a : compilation ciblée et globale (3097 jobs), audit des 2671 noms, aucun avertissement, anomalie ou divergence ; 240 modules, 4224 constantes distinctes, 4247 occurrences, 501 imports, 25 redondances, 15 origines multiples et une différence de corps signalée (nombre inchangé). Rapport temp/controle134-lc1lbnzb, sources 716e547327ac09d6d797e0c67b34d7464c57cd7d78fab7492371b89a61169a97.

## IX.E.6 — 151 candidat
8 nouveaux modules, 31 noms historiques ajoutés (dont 1 dans un module existant) ; 248 modules, 2702 noms. Référence 150a jusqu’au prochain contrôle promu.

## État formel 151a — IX.E.6 validé
151a : compilation ciblée et globale (3105 jobs), audit des 2702 noms, aucun avertissement, anomalie ou divergence ; 248 modules, 4271 constantes distinctes, 4294 occurrences, 519 imports, 25 redondances, 15 origines multiples et une différence de corps signalée (nombre inchangé). Rapport temp/controle134-ki4v4mjg, sources a228a1d37b2e29e0ca2828f7322becf9803f9440a397de9f68baa0868477e8f0.

## IX.E.7 — 152 candidat
5 nouveaux modules, 20 noms historiques ajoutés ; 253 modules, 2722 noms. Référence 151a jusqu’au prochain contrôle promu.

## État formel 152d — IX.E.7 validé
152d : build global 3110 jobs, 253 modules, 2722 noms historiques audités, axiomes usuels uniquement, zéro avertissement, anomalie ou divergence ; 4320 constantes distinctes, 4343 occurrences, 532 imports, 25 redondances, 15 origines multiples et une différence de corps signalée (nombre inchangé). Rapport promu temp/controle134-un6d4_dq, sources d0b9ce06227b955011b8c0b3422e5fe6831f6b0f1197f00cf79221afc5e83da1.

## Clôture documentaire 153
253 modules (154 Pavages, 97 Reseaux, 2 Topologie). Rapport 152d conservé, écarts documentaires uniquement. Voir [BILAN-153](BILANS/BILAN-153.md).

## IX.G.1 — 154 candidat
154 ouvre IX.G après 153 confirmé, T15/T16 approuvés, IX.H après IX.G. 254 modules, 2729 noms ; rapport 152d conservé jusqu’à promotion.

## État formel 154 — IX.G.1 validé
154 : build global 3111 jobs, 254 modules, 2729 noms historiques, 4333 constantes distinctes, 4357 occurrences, 533 imports, 25 redondances, zéro avertissement, anomalie ou divergence, axiomes usuels. 16 origines multiples, 1 origine externe, 1 différence de corps ; rapport promu temp/controle134-i60_2ns7, sources c1756ffb538abcf932b6d6ea47c88c660c617b3b690585e0795f0f6493151a24.

## IX.G.2–4 — 155 candidat
4 modules, 14 noms historiques supplémentaires ; 258 modules, 2743 noms. Référence 154 jusqu’à promotion.

## État formel 155b — IX.G.2–4 validé
155b : build global 3115 jobs, 258 modules, 2743 noms historiques, 4358 constantes distinctes, 4383 occurrences, 540 imports, 25 redondances, zéro avertissement, anomalie ou divergence, axiomes usuels. 16 origines multiples, 1 origine externe, 1 différence de corps (nombres inchangés). Rapport promu temp/controle134-0bveaegb, sources e7cf6c5fb434fd3aaba6e7e0141ae764f64c1cea9f0e3a964f71599281a6cb59.

## IX.G.5 — 156 candidat
4 modules, 15 noms historiques supplémentaires ; 262 modules, 2758 noms. Référence 155b jusqu’à promotion.

## État formel 156 — IX.G.5 validé
156 : build global 3119 jobs, 262 modules, 2758 noms historiques, 4412 constantes distinctes, 4437 occurrences, 558 imports, 25 redondances, zéro avertissement, anomalie ou divergence, axiomes usuels. 16 origines multiples, 1 origine externe, 1 différence de corps (nombres inchangés). Rapport promu temp/controle134-tc56sng6, sources 6fca1e38b9a9b047853070aa512943cf2bd5a82164ca8db0f23bc83f14567e2d.

## IX.G.6 — 157 candidat
3 modules, 16 noms historiques supplémentaires ; 265 modules, 2774 noms. Référence 156 jusqu’à promotion.

## État formel 157 — IX.G.6 validé
157 : build global 3122 jobs, 265 modules, 2774 noms historiques, 4442 constantes distinctes, 4467 occurrences, 563 imports, 25 redondances, zéro avertissement, anomalie ou divergence, axiomes usuels. 16 origines multiples, 1 origine externe, 1 différence de corps (nombres inchangés). Rapport promu temp/controle134-bxsjfwfg, sources 42e4b3176c7241f0d8fb6fdd0389dc9c811135ca030b8afa8ac26bf7a0365031.

## IX.G.7 — 158 candidat
3 modules, 18 noms historiques supplémentaires ; 268 modules, 2792 noms. Référence 157 jusqu’à promotion.

## État formel 158a — IX.G.7 validé
158a : build global 3125 jobs, 268 modules, 2792 noms historiques audités, axiomes usuels uniquement, zéro avertissement, anomalie ou divergence ; 4487 constantes distinctes, 4512 occurrences, 569 imports, 25 redondances, 16 origines multiples, 1 origine externe et 1 différence de corps signalée (nombres inchangés depuis 154). Rapport promu temp/controle134-3hw88hto, sources d952be5d859ba5f0c7f79ac497649c1bb1c58e9b695fbc95b13bb4c7b5d86a93.

## Clôture documentaire 159
268 modules (157 Pavages, 109 Reseaux, 2 Topologie). Rapport 158a conservé, écarts documentaires uniquement. Voir [BILAN-159](BILANS/BILAN-159.md).

## 161 — Candidat architectural
Référence validée : 158a, clôture 159. La nouvelle arborescence ne devient référence qu’après contrôle comparatif et confirmation. Voir [architecture](ARCHITECTURE-161.md).

## 161 — Migration architecturale validée
Rapport promu : temp/controle134-y8vg115v/rapport.json. 268 modules, 2792 noms historiques, 4487 constantes distinctes, 4512 occurrences, 569 imports, 25 redondances. Reconstruction complète réussie (3130 jobs), audit des axiomes usuels, tests et comparaison normalisée réussis ; zéro avertissement, anomalie ou divergence. Six occurrences à empreintes brutes modifiées, toutes concordantes après normalisation des noms privés. Les 184 déplacements n’altèrent ni les énoncés ni les preuves écrites. Référence scientifique inchangée depuis 159. Bilan documentaire [162](BILANS/BILAN-162.md) sans compilation.

## IX.H.1 — candidat 163
3 modules dans Graphes, 27 noms supplémentaires : 271 modules et 2819 noms historiques. Référence 161 (bilan 162) jusqu’à promotion.

## IX.H.1 — 163b et 164 candidats
163b compile entièrement, audit réussi, promotion différée en raison d’un unique avertissement stylistique. Lot 164 : nettoyage et 3 modules, 18 noms supplémentaires, soit 274 modules et 2837 noms candidats.

## Validation 164a
164a : 274 modules, 2837 noms historiques audités, 4559 constantes distinctes, 4584 occurrences, 579 imports, 25 redondances, zéro avertissement, anomalie ou divergence. Rapport promu temp/controle134-udw6wh9c. IX.H.1 validée : rang, indépendance, extension et maximalité des bases, conservation de connexité, forêts couvrantes.

## IX.H.2 — candidat 165
5 modules, 41 noms historiques supplémentaires ; 279 modules, 2878 noms candidats. Rapport 164a maintenu jusqu’à promotion.

## Validation 165d
165d : 279 modules, 2878 noms historiques, 4621 constantes distinctes, 4646 occurrences, 586 imports, 25 redondances, zéro avertissement, anomalie ou divergence. Rapport promu temp/controle134-dl_dw6xz. Les cinq modules de IX.H.2 sont validés.

## IX.H.3–4 — candidat 166
3 modules, 29 noms historiques supplémentaires ; 282 modules et 2907 noms candidats. Rapport 165d conservé jusqu’à promotion.

## Validation 166a
166a : 282 modules, 2907 noms historiques audités, 4665 constantes distinctes, 4690 occurrences, 591 imports, 25 redondances, zéro avertissement, anomalie ou divergence. Rapport promu temp/controle134-p1g6jam0. Les trois modules du polynôme de Tutte et des lois de suppression-contraction sont validés.

## IX.H.5–6 — candidat 167
3 modules, 23 noms historiques supplémentaires ; 285 modules, 2930 noms candidats. Rapport 166a maintenu jusqu’à promotion.

## Retour 167 et candidat 168
167 compile entièrement ; 2930 noms audités, 4693 constantes distinctes, zéro anomalie/divergence. Promotion différée pour un conseil de linter. 168 nettoie ce conseil et ajoute 3 modules d’exemples, 51 noms historiques supplémentaires ; 288 modules et 2981 noms candidats. Rapport 166a maintenu jusqu’à promotion.

## Validation 168a et bilan 169
168a : 288 modules, 2981 noms historiques audités, axiomes usuels uniquement, 4750 constantes distinctes, 4775 occurrences, 608 imports et 25 redondances, build global 3150 jobs. Zéro avertissement, anomalie ou divergence. Tests témoins réussis. Rapport promu temp/controle134-07ohmir8/rapport.json. Clôture documentaire uniquement ; rapport 168a conservé. Voir [Bilan 169](BILANS/BILAN-169.md).

## Validation 182c et clôture documentaire 183 — IX.I
311 modules, 3161 noms historiques audités (+23 modules, +180 noms depuis
169), axiomes usuels uniquement, build global 3173 jobs, 3 s. Contrôle
consolidé réussi : temp/controle134-966pgnbx/rapport.json ; 5031 constantes distinctes, 5056 occurrences, 660 imports, 30 redondances ; origines multiples 16, externes 1, différences de corps 1 ; sources SHA-256 6c1d0c656a113502a1c025e919ca838a8e86a16b19940069ee2bed4f76ea8886.
Zéro avertissement, anomalie ou divergence ; les observations de provenance
restent distinctes. Journal historique temp/theorie-182c-audit-global.9DHAhGAM.log.
Voir [bilan 183](BILANS/BILAN-183.md). Actualisation approuvée de la seule empreinte technique dans le pilote,
.gitignore seule divergence historique (voir section dédiée du bilan) ;
sources Lean, cinq fichiers techniques et méthodologie inchangés ; pause avant IX.J.

## Actualisation du miroir public — état 183
L'état scientifique 182c, clôturé en 183, est le nouvel état destiné à la
publication ordinaire à la suite du commit 169. Les huit pièces du rapport
promu sont copiées intégralement dans [Audit](Audit/LISTING.md) avec contrôle
des empreintes ; les archives, caches et journaux locaux restent exclus.
Aucun nouveau développement ou build n'est engagé lors de la publication.
IX.J non engagée. Le commit de publication doit être vérifié contre main
distant ; la référence scientifique reste 183.

## État SCIENTIFIQUE local 185 — IX.J.1 validée par B-003

Base publique 183 ad8d08e0060f511e329fa0174cddfeebbb86f70d ; IX.J.1
validée localement, pas de publication. 328 modules, 3377 déclarations
sélectionnées, 5338 constantes distinctes ; 5364 occurrences inspectées.
Build global 3190 jobs (6 s), AUDIT=OK 3377, aucun avertissement,
anomalie ni divergence. Préservation des 5031 constantes historiques
et 5056 occurrences : zéro écart. 17 modules et 216 noms ajoutés ;
307 constantes nouvelles dont 91 autres générées par Lean. Rapport
temp/controle134-xmt97a2i/rapport.json, empreinte
c3f9274a751e0323ae44bc593a74492f826d1d7552134ca0a1d952e05a3d0122.
Garde comparative testB-preservation.json ; B-001 à B-004 tracés dans
[bilan 185](BILANS/BILAN-185.md). Après clôture, seuls les documents
diffèrent du rapport (sources, outil, technique inchangés).
Documentation/Audit conserve l'état public 183, publication réservée à
la clôture de IX.J. Lean/Mathlib verrouillés, METHODOLOGIE inchangée.

## Actualisation du miroir public — état 185

19 décembre 2026 : publication du seul lot IX.J.1 autorisée par l’utilisateur.
Les huit pièces publiques sont des copies intégrales du contrôle B-003,
vérifiées par empreintes. Les 328 sources Lean concordent exactement avec
le rapport certifié. Aucun développement, build ou audit nouveau ;
méthodologie, outils et verrou technique inchangés. IX.J.2 non engagée.
La référence scientifique reste 185 ; publication Git à vérifier.

## Candidat local 187 — certification IX.J.2

355 modules, 3543 déclarations auditées, 5555 constantes distinctes, 5582 occurrences. Zéro avertissement, anomalie ou divergence. Préservation historique vérifiée dans le périmètre de la comparaison officielle. Voir [bilan 187](BILANS/BILAN-187.md). P3 acquise ; référence publique 185 inchangée.

## Confirmation scientifique 187 — IX.J.2 validée

P3 approuvée le 19 décembre 2026. 355 modules, 3543 déclarations auditées, 5555 constantes distinctes, 5582 occurrences, 746 imports directs, 37 redondances structurelles, 3217 tâches Lake. Aucun avertissement final, anomalie ou divergence ; axiomes usuels uniquement. Rapport original : temp/controle134-xw1xd04q/rapport.json, SHA-256 b345bf76ec17738ad9ae65c72e9658fefcb3059f3d9ad61077a2631f517094a9. Sources SHA-256 79ec4a4cf3fe5da2730fdd5342cabc09c4983af5748727ddbcba5ea5d4a0dd82. Les contrôles préalables de phase 6 confirment les empreintes des sources, de la technique, des outils et des pièces certifiées. Seul le groupe documentaire a évolué depuis la certification. Réserves historiques maintenues ; voir [bilan 187](BILANS/BILAN-187.md). Publication préparée sans nouvelle compilation ni nouvel audit. IX.J.3 non engagée.

## État validé 189 — certification définitive, P3 acquise

Référence scientifique antérieure : 187, commit `100f262b32ea715d87c05996f9a03ae610bcb1e2`. Le lot 189 constitue le nouvel état scientifique validé en P3.

| Indicateur | Lot 189 |
|---|---:|
| Modules | 382 |
| Jobs de compilation | 3244 |
| Déclarations auditées | 3866 |
| Constantes distinctes | 5964 |
| Occurrences inspectées | 5994 |
| Imports redondants | 40 |
| Origines multiples | 20 |
| Origines externes | 0 |
| Variantes de corps signalées | 1 |
| Avertissements | 0 |
| Anomalies | 0 |
| Divergences | 0 |

Rapport local : `temp/controle134-8aqezi3n/rapport.json`, SHA256 `ffbff4e6e697ce33820815e6d00820a9a33f8237ae0c1b622a32e59d91090770`. Lean 4.33.1 et Mathlib `0df444a360eaa60ab8c11dca51a86af692955474` inchangés.

Comparaison avec 187 : 409 constantes supplémentaires, aucune suppression historique, deux changements d’attribution de constantes générées, aucune autre variation signalée. Voir le [registre 189](ETUDES/ETUDE-189-INTEGRATION.md). Les pièces publiques de 189 sont préparées localement en phase 6 ; leur publication distante relève de la procédure Git autorisée.

### Préparation de publication 189

Les huit pièces publiques d’audit sont des copies intégrales vérifiées du contrôle définitif du 19 décembre 2026 à 17:08:55 UTC. Le contrôle préalable 086 confirme que seules les empreintes documentaires ont évolué ; sources, outils et technique demeurent conformes à la certification. Le périmètre nominatif de publication vérifié en 087 comprend 54 fichiers, dont 27 nouveaux modules Lean. Aucune nouvelle compilation ni aucun nouvel audit.

La publication distante est soumise à autorisation humaine explicite de push ; sa réalisation doit être constatée par comparaison des références Git locale et distante.

## Consolidation documentaire E7

Le lot 189 demeure la référence scientifique validée en P3 : 382 modules Lean, 3866 déclarations auditées et 5964 constantes distinctes. Ces trois indicateurs décrivent des périmètres différents et ne doivent pas être confondus. Lean 4.33.1 et Mathlib `0df444a360eaa60ab8c11dca51a86af692955474` restent les références techniques de cet état.

La consolidation E7 actualise la présentation scientifique des acquisitions 185, 187 et 189 : cas unitaires et pondérés, transferts particuliers et généraux, arbres et forêts enracinées, polynômes de bases et d’arbres, forêts doublement enracinées et séparatrices, mineurs principaux et quelconques, interfaces scientifiques fondées sur Mathlib.

Points d’entrée : [registre des théorèmes](../THEOREMES.md), [registre des définitions](../DEFINITIONS.md), [relations algébriques](Theoremes/Algebre-Arithmetique.md), [interfaces scientifiques](Theoremes/Fondations.md), [bilan 189](BILANS/BILAN-189.md) et [registre exhaustif 189](ETUDES/ETUDE-189-INTEGRATION.md).

E7 est une consolidation documentaire, sans nouveau lot scientifique, sans nouvelle compilation ni nouvelle certification. Les hypothèses des résultats électriques sont distinguées de la généralité algébrique du théorème de Chaiken. Les notices historiques et les conventions fondamentales sont conservées.

## État scientifique local certifié 190 — IX.J.4, P3 acquise

Certification officielle du 19 décembre 2026 : intégration de Mission018, théorème de transfert de courant de Burton–Pemantle. P1 et P2 acquis ; 39 objectifs couverts sur 39, 182 déclarations expérimentales traitées nominativement, 172 intégrées (12 définitions et 160 théorèmes), dix remplacées par réutilisation. Les 37 modules expérimentaux sont réorganisés en 19 modules officiels.

| Indicateur | Lot 189 | Lot 190 |
|---|---:|---:|
| Modules | 382 | 401 |
| Jobs de compilation | 3244 | 3786 |
| Déclarations auditées | 3866 | 4038 |
| Constantes distinctes | 5964 | 6209 |
| Imports directs | — | 835 |
| Imports redondants | 40 | 46 |
| Origines multiples | 20 | 20 |
| Origines externes | 0 | 1 |
| Variantes de corps signalées | 1 | 1 |
| Avertissements à examiner | 0 | 0 |
| Anomalies | 0 | 0 |
| Divergences | 0 | 0 |

Contrôle officiel 134b réussi en 59 secondes, code terminal 0 ; axiomes usuels uniquement. Rapport local : `temp/controle134-jfqrhrzd/rapport.json`, SHA256 `0886b951daf564003a692910524b37f9d03bd5726de9613cec95cad4eaa22d56`. Agrégat des sources : `2605ac4c3f290933d0968481cad21157b221674bd444b531ca7bf289c0273876`. Les quatorze pièces référencées dans le rapport ont satisfait aux contrôles d’empreintes.

Lean 4.33.1, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`, configuration technique et outils officiels inchangés. Aucun module scientifique historique modifié. Le différentiel officiel 189–190 signale exclusivement 245 additions de constantes. Les 37 sources expérimentales sont préservées.

Les six nouvelles redondances d’import sont identifiées ; leur maintien explicite est motivé et approuvé en P3. La nouvelle origine externe signalée, `ZMod.castHom.congr_simp`, est documentée sans attribution causale non établie. Les limites probatoires du manifeste expérimental et les distinctions de portée H7, J5, J7 et K7 sont maintenues.

Voir le [registre exhaustif 190](ETUDES/ETUDE-190-INTEGRATION.md) et le [bilan 190](BILANS/BILAN-190.md). Les empreintes documentaires du rapport correspondent à l’état lors de la certification, antérieur à la consolidation documentaire.

Le lot 190 constitue la référence scientifique approuvée en P3 le 19 décembre 2026. Le lot 189 demeure la dernière référence publiée : commit scientifique `9d0b7b8ff6221b57d03e3d510c6bb96516994808`, complété par E7 au commit public `fddf3e39d3bca0abc8fc480643f7331a182e0d0b`. Publication du lot 190 explicitement autorisée le 19 décembre 2026 ; préparation du commit officiel et vérification de concordance distante selon le protocole autorisé. IX.K et IX.L ne sont pas engagées.

## Lot 192 — État local certifié courant

- Mission020, IX.K.2 : 20/20 objectifs.
- 414 modules, 3890 jobs Lake.
- 4038 déclarations de la sélection historique auditées.
- 6938 constantes distinctes inspectées.
- 240/240 déclarations intégrées auditées, dont 215 publiques et 25 privées.
- 238/238 correspondances patrimoniales.
- Aucune anomalie, divergence ou alerte axiomatique.
- 23 signalements d’origine qualifiés ; 57 redondances d’importation qualifiées.
- Certification 134b : temp/controle134-cln7017w/rapport.json.
- SHA-256 : 2a0a366d45b8e207536ff422543ef809bf72b48c830e8275960fce63c3bafb96.
- P3 acquise le 22 décembre 2026 ; référence publiée : lot 191.

Voir le [bilan 192](BILANS/BILAN-192.md) et le [registre 192](ETUDES/ETUDE-192-INTEGRATION.md).

## Conservation historique vérifiée

6595/6595 constantes historiques conservées ; zéro disparition, modification de type normalisé, de corps normalisé ou d’axiomes. 343 constantes nouvelles distinctes. Deux changements d’attribution d’origine qualifiés, sans divergence.

## Publication effective — Lot 192

22 décembre 2026. Commit scientifique 08d47be17458d0eda6009b70abde209f44902540. Push sans forçage réussi ; concordance HEAD local, origin/main et HEAD distant vérifiée par la commande 098, statut 0. Sept sources certifiées intactes. Phase 6 achevée. IX.K.3, IX.K.4 et IX.L non engagées.
