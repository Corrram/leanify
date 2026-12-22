import GapUnblockJB956.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB956.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB956 "article.tex" using GapUnblockJB956.Proofs
