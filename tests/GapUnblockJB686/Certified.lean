import GapUnblockJB686.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB686.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB686 "article.tex" using GapUnblockJB686.Proofs
