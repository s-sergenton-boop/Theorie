# Méthodologie et mission du projet Theorie

<!-- theorie-030: reprise critique -->

## Mission initiale — transcription textuelle fournie par l’utilisateur

J'ai Lean/Mathlib d'installer sur mon ordinateur.
J'ai WSL/Ubuntu d'installer.
Le but de cette conversation est de formaliser les mathématiques en .lean en s'appuyant sur le travail de formalisation déjà effectué par MathLIB.
Pour cela tu peux lire et écrire dans le dossier ~/Theorie dans Ubuntu
Je peux télécharger des fichiers dans C:\Users\<utilisateur>\Downloads
Tu peux me donner des commandes à exécuter dans un terminal Ubuntu, pour lesquelles tu veilleras à ce que je puisse te donner la réponse du terminal simplement en validant une commande clip.exe et en faisant Ctrl + V.
Tu créeras dans ~/Theorie un fichier REPRISE.md, que tu actualiseras régulièrement. Lors d'une reprise de la conversatino dans une nouvelle conversation, le fichier REPRISE.md permettra de reprendre le travail interrompu. Le fichier REPRISE.md ne doit pas faire plus de 10000 caractères afin de ne pas encombrer le contexte de la nouvelle conversation.
Tu proposeras les principales théories qui sont pertinantes pour l'études des rectangles pavables par des carrés tous diférents (théorie des graphes, théories algébrique matricielle, etc.), et dans un second temps tu commenceras à formaliser en Lean cette théorie.
Tu peux lire aussi dans GitHub le fork lefttosolve2/open-math-agents si cela t'es utile.

## Mission initiale (rappel confirmé le 12 décembre 2026)
Formaliser les mathématiques en Lean/Mathlib, à partir des théories pertinentes pour les rectangles pavables par des carrés deux à deux différents. Proposer et étudier les principales théories avant de les formaliser : graphes, réseaux, algèbre matricielle, etc. Développer une bibliothèque réutilisable, en s'appuyant d'abord sur Mathlib. Les exemples de pavages ne sont pas la finalité exclusive du projet.

L'utilisateur dispose de Lean/Mathlib et WSL/Ubuntu. Le travail est effectué dans ~/Theorie. En pratique l'assistant prépare des fichiers/scripts téléchargeables, l'utilisateur les exécute localement et transmet les sorties ; l'assistant ne dispose pas d'un accès direct au PC. Le fork GitHub lefttosolve2/open-math-agents peut être consulté s'il est utile, sans obligation ni modification du dépôt.

## Méthode scientifique (directive de l'utilisateur)
1. Identifier la notion ou le résultat et sa pertinence pour le programme mathématique.
2. Consulter la littérature scientifique : articles originaux, ouvrages de référence, développements ultérieurs. Indiquer ce qui a réellement été lu (section/page/énoncé), et ce qui n'est encore qu'une piste bibliographique.
3. Comparer les définitions et les variantes, leurs hypothèses, leurs cas limites et leurs caractérisations ; préciser les différences de convention. Ne pas déduire une définition ou conjecturer une propriété à formaliser d'une simulation numérique.
4. Présenter les choix mathématiques et de représentation Lean, en distinguant notion classique, extension volontaire, construction auxiliaire et équivalence à démontrer. Soumettre les choix substantiels et changements d'orientation à l'utilisateur avant implantation.
5. Rechercher les notions et résultats déjà présents dans la version verrouillée de Mathlib. Réutiliser les interfaces existantes ; justifier les éventuels types ou lemmes nouveaux. Vérifier les signatures dans la version locale en cas de doute (documentation publique potentiellement d'une autre version).
6. Formuler les énoncés et leurs démonstrations mathématiques, puis formaliser et vérifier. Les calculs exacts peuvent certifier un exemple sous un critère mathématiquement justifié ; ne pas leur donner le rôle de fondement conceptuel ou de preuve d'une conjecture générale.
7. Compiler et auditer ; documenter les écarts, hypothèses et difficultés. Aucun sorry ni axiome supplémentaire dans les résultats annoncés comme validés.

## Trois validations indépendantes
- Conceptuelle : adéquation de la représentation et de la définition au concept visé.
- Mathématique : énoncé correct, portée, hypothèses, correspondance avec le résultat publié et justification de la preuve.
- Formelle : Lean accepte la déclaration et ses dépendances respectent la politique d'axiomes. Une compilation réussie ne valide pas à elle seule les deux autres dimensions.
Les résultats antérieurs à cette directive conservent leur état formel ; leur revue conceptuelle et bibliographique est à mener, sans les rejeter ni les modifier silencieusement.

## Conventions techniques et échanges
- Racine ~/Theorie. Téléchargements Windows : C:\Users\<utilisateur>\Downloads ; accès WSL /mnt/c/Users/<utilisateur>/Downloads. Scripts Bash numérotés. Commandes à fournir : mkdir -p ~/Theorie/temp ; bash /mnt/c/Users/<utilisateur>/Downloads/theorie-NNN.sh 2>&1 | tee ~/Theorie/temp/theorie-NNN.log ; iconv -f UTF-8 -t UTF-16LE ~/Theorie/temp/theorie-NNN.log | clip.exe ; retour Ctrl+V dans la conversation.
- Lean 4.37.1 verrouillé, Mathlib commit 58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf ; projet Lake natif. Aucun lake update ni changement des versions sans accord.
- .lake/packages est un répertoire local ; ses packages individuels sont liés à ~/Mathlib/formal-conjectures/.lake/packages (diagnostics 133 et 139). Vérifier les liens individuels ; ne jamais nettoyer ni modifier les dépendances partagées. .lake/build est le cache local persistant, pas un dossier temporaire.
- Verifier.sh : par défaut compilation incrémentale ; --audit compilation puis audit ; --check contrôle sans compilation ; --full reconstruction du cache local ; --clean suppression du cache local uniquement. Axiomes autorisés : propext, Classical.choice, Quot.sound. Éviter native_decide si son audit introduit un axiome supplémentaire. Replayed = messages du cache, pas recompilation.
- Documentation française, identifiants Lean anglais. Les scripts ne doivent pas écraser des sources inattendues ni annoncer un succès Lean non constaté. Le nombre de déclarations auditées n'est pas le nombre de théorèmes.
- Les fichiers jetables et journaux sont dans temp/ ; nettoyage régulier des fichiers connus, conserver le journal utile. Ne pas effacer de données inconnues ni toucher au cache Lake pour nettoyer temp.

## Documentation et reprise
REPRISE.md doit permettre de reprendre la conversation et rester strictement sous 10 000 caractères, avec une cible indicative de 6 000 à 8 000 caractères. Il indique la mission, les contraintes essentielles, le dernier état validé, les questions ouvertes et les fichiers à consulter à la demande. Les détails scientifiques et techniques sont conservés dans les sources, les études, les bilans et les résultats des outils de certification et d'inspection. Les anciens états sont conservés dans Archives/ ou dans l'historique Git, selon leur nature et les exigences de préservation. La consultation documentaire est ciblée et proportionnée au besoin scientifique ou opérationnel. Les fonctions respectives des documents actifs sont définies dans la section « Répartition documentaire ».


## Protocole de reprise critique (convenu après 029)

1. Repartir du texte original de la mission et des consignes complémentaires de l'utilisateur, non d'une succession de reformulations de l'assistant. REPRISE.md est une synthèse évolutive, pas une nouvelle mission.
2. Lire REPRISE.md pour situer le travail ; identifier le dernier état formel rapporté, les questions ouvertes et les décisions explicites. Une nouvelle conversation peut aider à réduire l'ancrage mais ne garantit ni l'absence de biais ni l'exactitude des réponses.
3. Réexaminer la pertinence des orientations proposées ; ne pas poursuivre mécaniquement la dernière piste. Distinguer une priorité explicitement choisie par l'utilisateur d'une suggestion antérieure de l'assistant. Présenter les choix substantiels avant implantation.
4. Consulter les documents spécialisés, les publications et les sources exactes seulement dans la mesure utile à la tâche. Vérifier les références, hypothèses et signatures dans les sources primaires ; signaler les lectures partielles et les incertitudes. Un document de travail rédigé par l'assistant n'est pas une source scientifique indépendante.
5. Distinguer validation conceptuelle (fidélité de la notion), mathématique (portée de l'énoncé et preuve), et formelle (Lean et axiomes). Les fichiers Lean établissent ce qui est effectivement énoncé ; le journal de compilation/audit établit ce qui a été accepté à ce moment-là. Aucun de ces éléments ne prouve automatiquement l'adéquation conceptuelle à la littérature.
6. Étudier les théories générales pertinentes, leurs différentes présentations scientifiques et les ressources Mathlib avant de choisir une représentation. Ne pas conjecturer une propriété ni définir une notion à partir de simulations numériques. Les certificats d'exemples exacts peuvent intervenir seulement après justification mathématique de leur cadre.
7. Conserver les acquis et documenter les désaccords, erreurs, variantes et changements motivés. Pas de modification silencieuse des définitions ni de dépendances. Reprendre périodiquement ce protocole, notamment aux changements d'orientation ou de conversation.

Sources de référence selon la question : instructions utilisateur pour les objectifs ; publications originales pour les notions et résultats publiés ; sources Mathlib à la révision installée pour les API ; sources Lean du projet et journaux pour les résultats effectivement implémentés et audités. Les synthèses de l'assistant sont des aides de travail à contrôler.

Limite d'accès : l'autorisation initiale concerne le dossier ~/Theorie, mais dans notre mode d'échange l'assistant ne dispose pas d'accès direct à WSL ; l'utilisateur exécute les scripts et communique les fichiers/sorties. Ne pas prétendre avoir consulté ou modifié un fichier local non transmis, ni compilé Lean si ce n'est pas le cas.


## Consolidation approuvée — transition 121 (14 décembre 2026)

Source : mission de transition transmise le 14 décembre 2026 et accord explicite de l’utilisateur sur la proposition d’ensemble. Voir [DECISIONS.md](Documentation/DECISIONS.md). Les décisions historiques ne sont pas des règles courantes.

### Autorité et critique
L’utilisateur est garant permanent de la continuité, de l’intégrité et des orientations ; il peut intervenir à tout moment. Les choix scientifiques substantiels, conventions et évolution générale relèvent de lui ; l’assistant prend les décisions techniques ordinaires dans le cadre approuvé. Il recherche erreurs et incohérences, expose les objections et désaccords, y compris envers ses propres propositions ; ne confirme pas une préférence au détriment de la justesse. Aucune proposition IA ne devient directive par simple répétition.

### Cycle scientifique et livraison
Identifier question et pertinence ; lire littérature (pages/sections réellement consultées), comparer définitions, variantes, hypothèses et cas limites, rechercher dans Mathlib verrouillée. Préparer les énoncés cibles, preuves mathématiques et dépendances, distinguer généralité et auxiliaires. Arbitrer les choix substantiels avant implantation. Livrer par lots cohérents ; viser 150–200 déclarations si pertinent, davantage si cohérent, sans quota de déclarations (accord 116). Regrouper les étapes compatibles lorsque pertinent et utile afin d’optimiser la conversation et les quotas d’usage (rappel explicite au retour 164a). Compiler séquentiellement, LEAN_NUM_THREADS=1 (WSL 7,6 Gio rapportés), poursuivre indépendants si échec, corriger ensemble, audit global une fois modules réussis. Pas d’approbation par lemme ; pas de modification inattendue.

### Validation critique
Consigner séparément validation conceptuelle, mathématique et formelle pour les résultats importants ; préciser périmètre, hypothèses et sources. États possibles : non examiné, proposé, examiné, validé dans un périmètre, à réexaminer. Avant annonce majeure, vérifier objets, hypothèses ajoutées, conclusions affaiblies, quantification, cas dégénérés, vacuité, fidélité aux résultats publiés, correspondance avec signatures Lean. Un build ciblé ne vaut pas audit global ; un audit ne vaut pas validation conceptuelle. Ne pas attribuer une validation rétrospective non réalisée.

### Reprise, clôture, prévention des dérives
Lire REPRISE.md pour situer le travail, se référer à la mission et aux règles applicables, identifier les décisions courantes et le dernier état validé ; consulter les documents, sources et journaux de manière ciblée et proportionnée au besoin. Réexaminer la pertinence des pistes ; signaler contradictions et erreurs anciennes, corriger avec trace. Clôturer un domaine par acquis, limites, candidats et prochaine action proposée ; évaluer avec l’utilisateur contexte, cohérence, corrections, productivité et qualité documentaire avant changement de conversation ou transition méthodologique. Ne pas prétendre mesurer exactement le contexte restant. Prévenir éloignement de la mission, généralisation injustifiée, spécialisation excessive, changements silencieux d’objectif, quantité au détriment de science, confiance dans synthèses, accumulation de règles IA, complexité et modifications techniques injustifiées. Préférer fidélité mathématique à facilité de formalisation. Proportionner la documentation à l’importance des résultats.

### Qualité Lean et clôture des orientations (accord 125)
Accord direct : « J'approuve ce principe » (après approbation explicite de l’objectif sans avertissement à la clôture de chaque grande orientation et de ne pas désactiver les linters pour masquer les avertissements). Traiter immédiatement les avertissements susceptibles d’affecter la validité formelle ; examiner les problèmes de généralité, de structure et de réutilisabilité au cours du développement si pertinent ; suivre et grouper les corrections stylistiques à la clôture de l’orientation. Relecture scientifique, correction groupée, compilation et audit global avant clôture. Viser zéro avertissement propre au projet, sans désactivation des linters ni dégradation des énoncés ou de la lisibilité. Complète 116. Voir [DECISIONS](Documentation/DECISIONS.md).

### Répartition documentaire
Les documents actifs remplissent les fonctions distinctes suivantes :

- **README.md** : présentation mathématique publique du projet, de ses résultats, de leurs limites et des développements récents, indépendamment de la nomenclature interne de travail.
- **REPRISE.md** : transmission du contexte opérationnel nécessaire à la poursuite des travaux.
- **METHODOLOGIE.md** : mission, principes et règles de conduite du projet.
- **BIBLIOGRAPHIE.md** : références scientifiques, lectures effectives et appréciations critiques.
- **DEFINITIONS.md** : conventions et distinctions conceptuelles utiles, non suffisamment explicites dans les sources.
- **THEOREMES.md** : synthèse structurée des acquis scientifiques, de leur portée et de leurs limites.
- **Documentation/DECISIONS.md** : traçabilité des décisions humaines, de leur provenance et de leur statut.
- **Documentation/PROGRAMME-IX-I-L.md** : programme scientifique prévisionnel approuvé.

Un document doit être actualisé lorsque sa fonction propre le nécessite, et non simplement parce qu'un nouveau lot scientifique a été intégré.

Les sources Lean constituent la référence des définitions formelles, des énoncés exacts et des preuves. Les outils de certification et d'inspection doivent être privilégiés pour les inventaires et les constats techniques qu'ils permettent d'établir directement.

Les études et bilans datés dans Documentation/ conservent leurs fonctions de traçabilité détaillée des investigations, intégrations et certifications, sans reproduction systématique de leur contenu dans les documents actifs.

La consultation documentaire doit être ciblée et proportionnée au besoin scientifique ou opérationnel.

Aucun document supplémentaire ne doit faire l'objet d'une obligation permanente de création, de consultation, d'actualisation ou de conservation active sans justification fonctionnelle et approbation de l'utilisateur.

Les informations scientifiques, méthodologiques, décisionnelles et probatoires originales doivent être préservées avant toute suppression, fusion ou mise en archive. Les archives sont figées et consultées lorsque le besoin le justifie.

**Tout ce qui est nécessaire doit être établi ; tout ce qui est établi ne doit pas nécessairement être longuement raconté, et rien ne doit être répété sans raison.**

Toute modification substantielle de la méthode requiert l'accord de l'utilisateur.


Historique intégral : METHODOLOGIE originale avant transition (archive locale : `Archives/Avant-transition-01/METHODOLOGIE.md`).
