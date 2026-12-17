# Théorie — proposition de réorganisation architecturale préalable à IX.H

**Statut actuel : migration 161 validée et promue ; [bilan 162](BILANS/BILAN-162.md).** Les sources, la configuration, les outils et les documents du projet n'ont pas été modifiés. Le candidat scientifique 160 reste en attente.

## 1. État de référence réellement examiné

La référence est 158a, suivie de la clôture documentaire 159 confirmée par l'utilisateur. La copie de travail contient aussi le candidat 160 préparé mais non validé ni annoncé comme installé. Pour isoler 159, les trois nouveaux modules GraphicRank, GraphicIndependence et GraphicBases ont été exclus de l'analyse ; les versions documentaires antérieures ont été reconstituées à partir des lots numérotés, sans toucher à la copie.

Les quatre empreintes ont été recalculées et concordent exactement avec l'état communiqué en 159 :

| Groupe | SHA-256 |
| --- | --- |
| sources | d952be5d859ba5f0c7f79ac497649c1bb1c58e9b695fbc95b13bb4c7b5d86a93 |
| technique | 402175f003664305f292e78bbf8ca4814b9ebf49b274220bedaaba469cd8f96d |
| outils | a9a3a4cda0fdfc71fb389f22532a4b891702079c14028c4a6158e6102f5dcc46 |
| documents | 2fc19d6b06e72daefdcd148684b0930347c9d6611a08818ad5f775e4d5a98416 |

L'analyse statique donne 268 modules, 2792 noms de la sélection historique, 569 imports directs (484 internes et 85 externes), 25 redondances. Absence de cycle au niveau des modules. Ces résultats concordent avec la compilation et les journaux fournis.

Dernier rapport promu : temp/controle134-3hw88hto/rapport.json, daté du 16 décembre 2026 à 09:47:41 UTC. Selon les journaux, 4487 constantes distinctes, 4512 occurrences, 16 origines multiples, une origine externe et un corps de variante différent, aucun avertissement, aucune anomalie ou divergence. Les fichiers de ce rapport ne sont pas présents dans la copie locale à disposition ; je n'affirme pas avoir relu leurs 4487 entrées. Le prochain script devra les vérifier directement sur la machine de l'utilisateur, contre leurs empreintes. Lean/Lake ne sont pas installés dans le présent espace de préparation.

## 2. Affectation proposée

Le fichier AFFECTATION-ARCHITECTURE.tsv contient exactement 268 lignes de données, une par module, avec module historique, destination, déplacement ou maintien, nombre d'imports internes directs, nombre de dépendants transitifs et remarques ciblées. Les noms de fichiers sont conservés, les noms de modules changent seulement lorsque le chemin change.

| Domaine | Effectif | Vocation principale |
| --- | ---: | --- |
| Fondations | 12 | Deux modules de topologie générale ; Cauchy–Binet, systèmes entiers, conoyaux, quotients marqués et conoyau de Gram abstrait |
| Graphes | 27 | Incidence, connexité, séparations, cycles/coupures, forêt et dualité, cartes, dessins, contractions géométriques |
| Reseaux | 65 | Théorie des réseaux électriques, dont 18 modules dans GroupesCritiques |
| Pavages | 37 | Géométrie, symétries, primitive et résultats d'ordre ; preuves d'existence générales |
| Interfaces | 50 | Correspondances entre géométrie des pavages et réseaux, niveaux, composantes, reconstruction, simplicité via séparations, arithmétique polaire appliquée aux pavages |
| Constructions | 19 | Assemblages, grilles, substitutions, évitement, famille large et rotors |
| Exemples | 44 | Cas certifiés, tests et comparaisons entre exemples |
| Certification | 14 | Certificats génériques (électriques, matriciels, combinatoires, géométriques), et non leurs instanciations particulières |
| **Total** | **268** | **184 déplacements et 84 maintiens** |

Sous-dossiers introduits dès maintenant :
- Reseaux/GroupesCritiques/ : 18 modules ; les 47 autres modules de Reseaux sont directement sous leur racine.
- Exemples/Rectangle32x33/ : 13 modules.
- Exemples/Carre112x112/ : 13 modules.
- Exemples/Rectangle130x79/ : 11 modules.
- 7 modules directement dans Exemples : comparaisons communes, tests, exemple de cartes parallèles, WideExample4 (un seul fichier pour 2913×1101).

Pas de dossier supplémentaire créé par anticipation. Les 3 modules du candidat 160, lorsque révisés et installés après clôture, auront vocation à rejoindre Graphes, sous réserve d'adaptation de ses imports et d'une validation indépendante. Ils ne sont pas compris dans les effectifs.

### Arbitrages significatifs

1. Reseaux.Basic contient Network et les fonctions de courant/divergence. Reseaux.Dirichlet contient Step, Adj, Reaches et des résultats électriques. Les deux restent entiers dans Reseaux : éviter leur scission et maintenir des preuves inchangées. Ce choix explique certains imports de Graphes vers Reseaux. Des modules de Graphes comme RootedForests exploitent aussi des résultats de déterminants. Les dossiers représentent une vocation dominante, pas une hiérarchie stricto sensu.
2. Les fonctions matricielles abstraites (IntegerMatrixCokernel, IntegerPolarQuotient, IncidenceCokernel, MarkedIntegerQuotients, etc.) migrent vers Fondations en conservant Theorie.Reseaux. DeletedRowCokernel demeure dans GroupesCritiques malgré sa nature algébrique, parce que son import historique CriticalEdgeClasses est conservé. Son éventuel découplage est un chantier ultérieur, distinct.
3. Les méthodes génériques IntegerSmithCertificate, IntegerSmithCokernel, IntegerCertificates, les certificats orbitaux et les certificats géométriques de simplicité sont dans Certification ; les preuves avec matrices ou données concrètes sont dans Exemples. PolarQuotientCyclic appartient à Certification puisqu'il établit une méthode de certification de quotient cyclique à partir des coordonnées, indépendamment du choix d'un réseau particulier.
4. ElementaryTwoPole et ElementarySeries traitent de familles paramétrées, et pas seulement d'un témoin numérique : Reseaux. WideRectangleLevels appartient à Constructions malgré sa dimension d'interface.
5. Les deux modules Topologie deviennent Fondations/HorizontalSegments.lean et Fondations/IntersectionGraph.lean. Aucun renommage de Theorie.Topologie.
6. L'ordre minimal et l'existence de pavages ne deviennent pas des exemples sous prétexte d'utiliser un témoin explicite. Existence et OrderSpectrum restent dans Pavages.

### Dépendances d'exemples déjà présentes

Deux imports directs seulement vont d'un module non classé Exemples vers Exemples :

- Pavages.Existence → Exemples.Rectangle32x33.Example32x33 ;
- Pavages.OrderSpectrum → Exemples.Rectangle32x33.Example32x33.

Il s'agit de preuves d'existence/minimalité qui utilisent un témoin. Il y a 20 modules hors Exemples ayant une dépendance transitive historique au témoin, signalés dans la table (dont les deux précédents). Aucun autre témoin n'est importé directement par la théorie générale. Ces dépendances ne sont pas nouvelles. Important : ne pas masquer ces cas, ne pas les supprimer artificiellement, ne pas déménager tous leurs dépendants dans Exemples. Une séparation ultérieure d'OrderSpectrum en partie universelle et preuve d'atteinte serait possible, mais serait une refactorisation et n'appartient pas à cette migration. Aucun nouvel import vers Exemples ne sera accepté sans justification explicite ; dans cette migration le graphe complet doit être identique modulo la table.

### Simulation statique effectuée (sans écrire dans le projet)

- Table bijective de 268 origines vers 268 destinations ; aucune collision de chemin, y compris sans distinction de casse.
- Remplacement simulé des seuls identifiants de modules dans les lignes import : 294 lignes changeraient.
- Pour chaque fichier, toute partie autre que les imports est identique ; liste d'imports ordonnée identique après application de l'inverse de la table.
- Le graphe orienté entier est donc isomorphe, avec ses 484 arcs internes, 85 imports externes et 25 redondances. Les arcs et l'ordre des imports individuels restent inchangés. Aucune affirmation d'optimalité d'une partition du graphe n'est faite.

## 3. Protocole proposé — migration, pas refactorisation

L'utilisateur approuve d'abord l'affectation et confirme sa sauvegarde complète. Ensuite, un lot architectural unique regroupe la préparation, le déplacement, l'adaptation des outils et le contrôle ; un lot de clôture documentaire suivra si la validation réussit. La numérotation du candidat 160 est réservée : utiliser 161 pour la migration et un nouveau numéro pour la réédition de IX.H.1 après le bilan. Pas d'installation de 160 dans sa forme actuelle.

### A. Précontrôles et référence renforcée (aucune recompilation préalable)

1. Vérifier les quatre empreintes 159, le pointeur du dernier contrôle promu, les empreintes des fichiers du rapport et les versions/verrous de dépendances, via les outils existants. Si un autre état est détecté, arrêter avant déplacement ; ne pas supposer que le candidat 160 est installé.
2. Lire et comparer imports.json au graphe calculé des 268 sources, vérifier index.tsv et inventaire.jsonl ainsi que les 2792 noms de l'audit historique. Conserver intégralement le rapport 158a.
3. Point important : l'inspecteur actuel enregistre typeHash, signature, typeDeps, bodyDeps et sameBody (comparaison entre variantes dans un même environnement), mais **pas** d'empreinte du corps permettant la comparaison avant/après. Une comparaison des seules dépendances du corps ne garantit pas la conservation du corps. Ajouter une inspection de migration réutilisant l'inspecteur et ajoutant une empreinte structurelle du corps pour chaque occurrence, y compris les preuves et les définitions privées ; exécuter cette inspection avant le déplacement sur les oleans déjà validés. Pas de nouveau build si le cache est bien à jour. Baseline distincte du rapport 158a, version et empreintes enregistrées.
4. Produire des empreintes brutes de type et de corps, et des empreintes normalisées par la table des noms de modules dans les identifiants privés générés par Lean. Le jeu de comparaison doit inclure aussi les signatures rendues, les dépendances des types et corps, la nature, les axiomes, la visibilité, les instances, les occurrences et les propriétaires. La normalisation est strictement limitée aux préfixes des noms privés incorporant le module, et vérifiée contre les collisions ; pas de remplacement arbitraire de noms publics. Ne pas traiter les empreintes comme des preuves formelles d'identité ; en cas d'écart, fournir les expressions et dépendances concernées pour examen ciblé. Préserver l'ordre des imports de l'inspection de référence en transportant la liste historique par la table.

### B. Installation architecturale atomique du point de vue du contrôle

1. Sauvegarder la liste exacte des fichiers concernés, les anciennes versions des outils et fichiers techniques, les quatre empreintes. La sauvegarde intégrale précède le lot, et une copie de secours ciblée est créée par le script. Préparer et vérifier le candidat dans un répertoire temporaire, précontrôler tous les chemins et collisions avant de déplacer. En cas d'échec d'écriture ou d'empreinte post-installation, restaurer à partir de la sauvegarde ciblée ; en cas d'échec Lean, garder le rapport précédent et le candidat identifié pour correction ou retour arrière explicite. Pas de suppression non ciblée des sources.
2. Déplacer fichiers et réécrire seulement les cibles des lignes import du projet, en conservant ordre et imports Mathlib. Aucun changement de namespace, de nom public, de définition, de preuve, de #print axioms dans cette étape. Conserver les feuilles de fichiers, pas de modules de compatibilité supplémentaires ni de fichiers dupliqués. Vérifier les empreintes de tous les textes hors imports avant toute compilation.
3. Actualiser lakefile.toml : globs/targets des huit domaines, avec globs récursifs appropriés. Conserver lean-toolchain et lake-manifest.json à l'identique, ainsi que les dépôts Mathlib et associés. Pas de lake update, pas de nettoyage des dépendances partagées. Mise à jour explicite de l'empreinte technique attendue (le verrou technique actuel se réfère à la configuration 132).
4. Actualiser Outils/theorie.py et Verifier.sh ensemble : découverte récursive des sources et des LISTING, affichage des nouveaux modules, calcul d'empreintes et sélection des noms indépendante de la racine des dossiers. Pour les sources existantes, la table fournit le préfixe de namespace historique : Theorie.Pavages, Theorie.Reseaux ou Theorie.Topologie ; les cinq noms historiques ajoutés manuellement demeurent. Pour les futurs modules, utiliser une convention explicite (préfixe déclaré ou nom pleinement qualifié) sans supposer que le chemin coïncide avec le namespace. Mutualiser la sélection pour éviter la duplication dans Verifier.sh. Exiger exactement les 2792 mêmes noms lors de la migration, et conserver les tests de l'audit. Adapter la règle ancienne « pas de retour vers Pavages » : ne pas l'abolir ; vérifier les dépendances sur les familles historiques remappées, et introduire le contrôle des imports d'Exemples avec liste d'exceptions explicites. Le graphe de référence exact est imposé à ce lot ; aucun cycle de modules. La découverte des documents doit inclure les nouveaux sous-répertoires sans inclure les caches, les rapports temporaires ni les archives figées. Ajouter la table de correspondance aux éléments contrôlés.
5. Mettre à jour la documentation active : LISTING de racine et sous-dossiers, REPRISE (moins de 10 000 caractères), THEOREMES, DEFINITIONS, METHODOLOGIE si elle contient des chemins d'outils obsolètes (sans réécrire les règles originales), EVOLUTIONS, ETAT-REFERENCE et notices de navigation. Distinguer soigneusement chemins de modules et qualificateurs de déclarations ; pas de remplacement global aveugle. Garder les bilans, études et rapports historiques tels qu'ils ont été établis ; renvoyer via table de correspondance lorsqu'ils citent les anciens chemins. Les archives restent figées. Indiquer les appartenances scientifiques secondaires au registre de navigation plutôt que scinder artificiellement les modules.

### C. Une reconstruction complète et un contrôle consolidé

1. Après installation et validation statique, vérifier le cache local et retirer uniquement les anciens artefacts de compilation propres au projet (à l'aide du mode --clean existant ou déplacement du seul .lake/build vers une sauvegarde ciblée). Ne jamais toucher .lake/packages, ni les fichiers ou caches Mathlib communs. Puis un seul contrôle global lance le build complet des sources projet et l'audit. LEAN_NUM_THREADS=1, traitement séquentiel ; pas de build intermédiaire par domaine.
2. Réexécuter les tests témoins et invalides, audit historique, inspection consolidée enrichie. Vérifier les quatre empreintes avant/après le contrôle, les packages et versions verrouillés.
3. Dans une garde exécutée **avant** la promotion du rapport (validate(guard=...) existe déjà), comparer les deux états. Exiger :
   - 268 modules, bijection des chemins, 2792 noms historiques exactement ;
   - imports directs, ordre, fermetures, dépendances inverses et redondances identiques modulo table ;
   - ensemble des déclarations publiques, signatures, natures, instances, axiomes et données structurelles identiques, propriétaires et occurrences transportés ;
   - égalité des empreintes des types et corps normalisés, et des ensembles de dépendances formelles normalisés ; distinction des différences de noms privés ou générés intrinsèques à un changement de module ;
   - zéro nouvelle anomalie, divergence ou avertissement ;
   - comparaison individuelle des variantes et des origines, en particulier widePair.eq_def et Submodule.quotEquivOfEq.congr_simp. Les nombres 4487, 4512, 16, 1, 1 sont la référence, pas une preuve d'identité ; chaque différence de compteur ou de résolution doit être justifiée nominativement.
4. Si un écart subsiste, le rapport de migration contient ancien/nouveau, nature, impact et justification proposée ; pas de promotion automatique. Les corrections purement techniques sont regroupées et motivées. Un changement scientifique n'est pas assimilé à une conséquence de renommage : il requiert évaluation et accord distincts. Aucune désactivation des linters. La capture renforcée initiale et le build consolidé sont les seuls passages Lean nécessaires en cas de succès (les témoins existants sont conservés).

### D. Clôture avant reprise scientifique

Bilan spécifique : arborescence finale, table des déplacements, état technique et scientifique, contrôles et variations résolues, exceptions anciennes de dépendances, chemins nouveaux, limites. Conservation du rapport ancien et du nouveau rapport, ainsi que des données du comparateur. Documentation actualisée sans nouveau build si elle seule change. Ensuite seulement préparer une version actualisée du lot IX.H.1 ; vérifier sa base d'empreintes, ses imports et son appartenance à Graphes, sans mélange avec la migration.

## 4. Décision attendue

Demande d’accord historique, désormais satisfaite : valider ou amender la table d'affectation et le protocole. Les quatre points à entériner sont : préservation intégrale des namespaces publics ; absence de renommage des feuilles et de façades de compatibilité ; maintien documenté des deux imports de témoin existants et des 20 dépendances transitives ; bilan propre à l'architecture avant la reprise de IX.H. Aucune modification du projet tant que l'accord et la sauvegarde annoncée ne sont pas confirmés.


## Livraison 161
La correspondance exhaustive exploitable par machine est Outils/Architecture161.json. Les anciens chemins dans les bilans et études sont historiques. Empreintes structurelles Lean brutes et normalisées ; identité textuelle hors imports contrôlée séparément.

Les sections de proposition et de protocole ci-dessus restent historiques. Le résultat effectif est consigné au bilan 162, qui identifie les six occurrences dont les empreintes brutes ont changé. Aucun développement scientifique n’a été installé pendant cette migration.
