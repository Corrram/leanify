import GapEtaleExtensionCotangent.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapEtaleExtensionCotangent.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapEtaleExtensionCotangent "article.tex" using GapEtaleExtensionCotangent.Proofs
