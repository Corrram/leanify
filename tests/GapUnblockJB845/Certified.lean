import GapUnblockJB845.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB845.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB845 "article.tex" using GapUnblockJB845.Proofs
