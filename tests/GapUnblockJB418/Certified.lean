import GapUnblockJB418.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB418.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB418 "article.tex" using GapUnblockJB418.Proofs
