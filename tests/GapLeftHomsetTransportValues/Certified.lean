import GapLeftHomsetTransportValues.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapLeftHomsetTransportValues.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapLeftHomsetTransportValues "article.tex" using GapLeftHomsetTransportValues.Proofs
