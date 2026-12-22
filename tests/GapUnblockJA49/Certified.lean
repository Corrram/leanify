import GapUnblockJA49.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapUnblockJA49.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapUnblockJA49 "article.tex" using GapUnblockJA49.Proofs
