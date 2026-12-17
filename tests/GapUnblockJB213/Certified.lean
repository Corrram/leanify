import GapUnblockJB213.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB213.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB213 "article.tex" using GapUnblockJB213.Proofs
