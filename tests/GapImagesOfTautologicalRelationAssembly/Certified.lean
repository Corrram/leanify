import GapImagesOfTautologicalRelationAssembly.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapImagesOfTautologicalRelationAssembly.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapImagesOfTautologicalRelationAssembly "article.tex" using GapImagesOfTautologicalRelationAssembly.Proofs
