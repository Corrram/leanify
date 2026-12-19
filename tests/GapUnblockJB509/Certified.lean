import GapUnblockJB509.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJB509.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJB509 "article.tex" using GapUnblockJB509.Proofs
