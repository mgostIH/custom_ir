fn main() -> std::process::ExitCode {
    ir_cli::run(std::env::args_os().skip(1))
}
