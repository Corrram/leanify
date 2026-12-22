import GapUnblockJB249.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB249.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB249 "article.tex" using GapUnblockJB249.Proofs
